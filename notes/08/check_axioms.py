"""Check names and exact axiom sets against the list of audited declarations."""
from pathlib import Path
import re, sys
expected = re.findall(r"^#print axioms ([\w.']+)$", Path('Audit.lean').read_text(), re.M)
assert len(expected) == len(set(expected)) == 70
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in sys.argv[1:]:
    rows = Path(name).read_text().splitlines()
    if len(rows) != len(expected):
        raise SystemExit(f"{name} has {len(rows)} lines, expected {len(expected)}")
    for line, decl in zip(rows,expected):
        head = repr(decl)
        if line == head + ' does not depend on any axioms':
            continue
        prefix = head+' depends on axioms: ['
        if not line.startswith(prefix) or not line.endswith(']'):
            raise SystemExit(f"Unexpected output in {name}: {line}")
        extra = set(line[len(prefix):-1].split(', ')) - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms for {decl}: {extra}")
    print(f"PASS. {name} checked all {len(expected)} declarations.")
