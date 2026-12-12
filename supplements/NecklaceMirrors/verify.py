"""Compile in an empty output directory using the active project's Lean paths."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
manifest = json.loads((root/'sources.json').read_text(encoding='utf8'))
env = dict(os.environ)
env.setdefault('LEAN_NUM_THREADS','2')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
options = ['lean','-DautoImplicit=false','-DwarningAsError=true']
version = subprocess.check_output(['lean','--version'],text=True).strip()
print(version, flush=True)
if 'version 4.33.1,' not in version:
    raise SystemExit('Use the pinned Lean 4.33.1 toolchain.')
with tempfile.TemporaryDirectory(prefix='lean-audit-') as tmp:
    env['LEAN_PATH'] = tmp + os.pathsep + env.get('LEAN_PATH','')
    directory = root/'lean'
    for module, sha in manifest.items():
        path = directory/(module+'.lean')
        if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
            raise SystemExit(f'Digest mismatch for {path.name}')
        print(f'{path.name}  SHA-256 {sha}',flush=True)
        subprocess.run(options+['-o',str(Path(tmp)/(module+'.olean')),path.name],
                       check=True,cwd=directory,env=env)
    transcript = subprocess.check_output(options+['Audit.lean'],cwd=root,env=env,text=True)
    print(transcript,flush=True)
    text = (root/'Audit.lean').read_text(encoding='utf8')
    names = re.findall(r'^#print axioms (\S+)$',text,re.M)
    if not names or names != re.findall(r'^#check (\S+)$',text,re.M):
        raise SystemExit('Incomplete audit')
    for name in names:
        match = re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",transcript,re.S)
        if match:
            used = set(re.split(r',\s*',match[1].strip()))
            if not used <= allowed:
                raise SystemExit(f'Review axioms of {name}: {used - allowed}')
        elif f"'{name}' does not depend on any axioms" not in transcript:
            raise SystemExit(f'Missing axioms for {name}')
    print('Axiom checks passed for',len(names),'declarations.',flush=True)
    subprocess.run(['leanchecker','-v',*manifest],cwd=tmp,env=env,check=True)
    print('Kernel replay passed for',len(manifest),'modules.',flush=True)
