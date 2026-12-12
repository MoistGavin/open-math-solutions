"""Create a staging directory with the sequence pages and four tracker edits.

    python3 web/merge.py INPUT_TRACKER_DIR NEW_OUTPUT_DIR

The input is read only. Inspect the staged files and use the normal publisher
to deploy them. Re-running on a later tracker preserves unrelated edits.
"""
import re
import sys
import hashlib
import json
import textwrap
from pathlib import Path
from records import entries, record, root, host

def digest(data):
    return hashlib.sha256(data).hexdigest()[:16]

def once(body, needle, replacement):
    if body.count(needle)!=1:
        raise ValueError(f'Expected exactly one occurrence of {needle!r}')
    return body.replace(needle,replacement,1)

def replace_version(body, key, data):
    body, count = re.subn(re.escape(key)+r'\?v=[a-f0-9]{16}\b', key+'?v='+digest(data), body)
    if count!=1:
        raise ValueError(f'Expected exactly one version link for {key}')
    return body

def inject(body, tag, anchor, value, html=False):
    start,end=((f'<!-- begin {tag} -->',f'<!-- end {tag} -->') if html
               else (f'/* begin {tag} */',f'/* end {tag} */'))
    chunk=start+'\n'+value+'\n'+end
    if start in body or end in body:
        if body.count(start)!=1 or body.count(end)!=1:
            raise ValueError(f'Incomplete marker for {tag}')
        old=body[body.index(start):body.index(end)+len(end)]
        return once(body,old,chunk)
    return once(body,anchor,anchor+'\n'+chunk)

def merge(source):
    names=['findings.js','proof-packages.json','app.js','index.html']
    files={key:(source/key).read_bytes() for key in names}
    findings,packages,app,index=[files[key].decode('utf-8') for key in names]
    if '/* begin sequence-project */' not in findings and re.search(r'\bsequences\s*:',findings):
        raise ValueError('Project name already used')
    if '/* begin sequence-records */' not in findings:
        for e in entries:
            if re.search(r"""\b(?:id)["']?\s*:\s*["']"""+re.escape(e['slug'])+r"""["']""",findings):
                raise ValueError('Existing entry for '+e['slug'])
    findings=inject(findings,'sequence-project','export const projects = {',
                    '  sequences: {name: "Interactive proofs", profile: "'+host+'solutions.html"},')
    data=json.dumps([record(e) for e in entries],ensure_ascii=False,indent=2)
    findings=inject(findings,'sequence-records','export const findings = [',
                    textwrap.indent('...'+data+',','  '))
    files['findings.js']=findings.encode()
    pkgs=json.loads(packages)
    own=[{'title':e['question']+' · '+e['heading']+' · Lean proof','url':e['notes']} for e in entries]
    packages=own+[p for p in pkgs if p['url'] not in {q['url'] for q in own}]
    files['proof-packages.json']=(json.dumps(packages,ensure_ascii=False,indent=2)+'\n').encode()
    app=replace_version(app,'findings.js',files['findings.js'])
    app=replace_version(app,'proof-packages.json',files['proof-packages.json'])
    files['app.js']=app.encode()
    if 'href="/solutions.html"' not in index:
        anchor='<a href="/physics.html">Physics</a>'
        index=once(index,anchor,'<a href="/solutions.html">Interactive proofs</a>'+anchor)
    index=re.sub(r'(<a href="/solutions\.html">)(?:Sequences|Sequence proofs)(</a>)',r'\1Interactive proofs\2',index)
    title=re.search(r'<h2 id="latest-title">[^<]+</h2>',index)
    if not title and '<!-- begin sequence-links -->' not in index:
        raise ValueError('Missing latest section')
    links=' · '.join(f'<a href="/{e["path"]}">{e["short"]} ({e["question"]})</a>' for e in entries)
    index=inject(index,'sequence-links',title[0] if title else '',
                 '      <p><a href="/solutions.html"><strong>Interactive proofs</strong></a> · '+links+'</p>',True)
    index=replace_version(index,'app.js',files['app.js'])
    files['index.html']=index.encode()
    for leaf in sorted((root/'site').iterdir()):
        if not leaf.is_file() or leaf.suffix not in {'.css','.js','.html'}:
            continue
        if leaf.name in names:
            raise ValueError('Page conflicts with tracker')
        if (source/leaf.name).exists() and '/* begin sequence-project */' not in (source/'findings.js').read_text(encoding='utf-8'):
            if (source/leaf.name).read_bytes()!=leaf.read_bytes():
                raise ValueError('Existing unrelated file '+leaf.name)
        files[leaf.name]=leaf.read_bytes()
    return files

if __name__=='__main__':
    if len(sys.argv)!=3:
        sys.exit(__doc__)
    source,target=map(Path,sys.argv[1:])
    files=merge(source)
    target.mkdir(parents=True,exist_ok=False)
    for name,buf in files.items():
        (target/name).write_bytes(buf)
        print(digest(buf),name)
