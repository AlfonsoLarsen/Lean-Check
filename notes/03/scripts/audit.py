"""Check source hygiene and the output of the Lean axiom queries."""
import re,sys
from pathlib import Path
files=sorted(Path('.').glob('*.lean'))
for d in ('Kepler','V2','Seam'):
    files.extend(sorted(Path(d).glob('*.lean')))
bad=re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b")
for file in files:
    for n,line in enumerate(file.read_text(encoding='utf-8').splitlines(),1):
        if bad.search(line):
            raise SystemExit(f'Unexpected token at {file}:{n}: {line}')
print('Clean Lean sources:',len(files))
if len(sys.argv)>1:
    s=Path(sys.argv[1]).read_text(encoding='utf-8')
    if re.search(r'\b(?:warning|error):|sorryAx',s):
        raise SystemExit('Diagnostics found')
    query=set(re.findall(r'^#print axioms (.+)$',Path('Verify.lean').read_text(),re.M))
    targets={"Seam."+t for t in ("seam_rational_function","seam_summable","binary_signs",
        "lambert_noninteger_ratio","lambert_plus_noninteger_ratio","fibonacci_noninteger_ratio",
        "lucas_noninteger_ratio","pell_noninteger_ratio")}
    if not targets.issubset(query):raise SystemExit('Missing target in Verify.lean')
    reports=re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]",s,re.M)
    good={'propext','Classical.choice','Quot.sound'}
    checked=set()
    for name,a in reports:
        axioms={t.strip() for t in a.split(',')}
        if (axioms-good) or (name in targets and axioms!=good):
            raise SystemExit(f'Unexpected dependencies for {name}: {a}')
        checked.add(name)
    checked.update(re.findall(r"^'(.+)' does not depend on any axioms",s,re.M))
    if query!=checked:raise SystemExit(f'Check report coverage: {query^checked}')
    print('Axiom queries verified:',len(query))
    print('Main statement, convergence, sign lemma and five controls depend only on propext, Classical.choice and Quot.sound.')
