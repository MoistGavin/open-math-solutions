"""Validate the public Lean audit against a clean compiler transcript."""
from pathlib import Path
from hashlib import sha256
import re
import sys

root = Path(__file__).resolve().parents[1]
audit = (root / "Audit.lean").read_text()
transcript = sys.stdin.read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = re.findall(r"^#print axioms (\S+)$", audit, re.M)
if not names or set(names) != set(re.findall(r"^#check (\S+)$", audit, re.M)):
    sys.exit("Missing a theorem or dependency check")
for name in names:
    pattern = "'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]"
    match = re.search(pattern, transcript, re.S)
    if match:
        extras = set(re.split(r",\s*", match[1].strip())) - allowed
        if extras:
            sys.exit(f"Unapproved axiom for {name}: {sorted(extras)}")
    elif f"'{name}' does not depend on any axioms" not in transcript:
        sys.exit(f"Missing dependency report for {name}")
for path in sorted((root / "checks").glob("*.txt")):
    hashes = re.findall(r"^(\w+\.lean)  SHA-256 ([0-9a-f]{64})$", path.read_text(), re.M)
    for filename, digest in hashes:
        if sha256((root / "lean" / filename).read_bytes()).hexdigest() != digest:
            sys.exit(f"Source digest mismatch for {filename}")
print(f"Checked dependency reports for {len(names)} declarations.")
