"""Derive a complete theorem inventory and check its Lean axiom receipt."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
audit = root/'Audit.lean'
names = []
for path in sorted(root.glob('*.lean')):
    if path == audit:
        continue
    s = path.read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|opaque)\b', s):
        raise SystemExit(f'unapproved declaration or tactic in {path.name}')
    ns = []
    for l in s.splitlines():
        if l.startswith('namespace '):
            ns.append(l.split()[1])
        if l.startswith('end '):
            assert l.split()[1] == ns.pop()
        if l.startswith('theorem '):
            names.append('.'.join(ns+[l.split()[1]]))
    assert not ns
audit.write_text("import Matching\n\n" + ''.join(f'#print axioms {n}\n' for n in names)
                 + '\n' + ''.join(f'#check {n}\n' for n in names))
out = subprocess.check_output(['lake','env','lean',audit.name],cwd=root,text=True)
lines = out.splitlines()
deps = set()
for name,line in zip(names,lines,strict=False):
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
    if not m or m[1] != name:
        raise SystemExit(line)
    if m[2]:
        deps.update(m[2].split(', '))
if len(lines) < 2*len(names) or deps - {'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('incomplete audit or unexpected dependencies')
(root/'axioms.txt').write_text(out)
print(f"{len(names)} theorems checked. Axiom union = {sorted(deps)}")

# Export complete types without shortening or inferring assumptions from prose.
types = {}
for line in lines[len(names):]:
    if line.startswith("FE."):
        name = line.split()[0]
        types[name] = line
    else:
        types[name] += ' ' + line.strip()
if list(types) != names:
    raise SystemExit("Lean signature inventory mismatch")
with (root/'assumptions.tsv').open('w') as f:
    print("theorem", "Lean signature", "axiom receipt", sep='\t', file=f)
    for name, receipt in zip(names,lines):
        print(name, types[name], receipt, sep='\t', file=f)
