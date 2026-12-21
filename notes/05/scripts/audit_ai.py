"""Audit all exported theorem/lemma statements of this branch and their Lean output."""
import re
from pathlib import Path
src = [Path("AI.lean"), *sorted(Path("AI").glob("*.lean"))]
all_src = [p for p in Path(".").rglob("*.lean") if ".lake" not in p.parts and ".git" not in p.parts]
bad = re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by)\b")
for p in all_src:
    for i,line in enumerate(p.read_text().splitlines(),1):
        if bad.search(line):
            raise SystemExit(f"Unexpected token {p}:{i} {line}")
print('Lean files scanned:', len(all_src))
expected = set()
for p in src:
    ns = 'SeamAI.'
    for l in p.read_text().splitlines():
        if re.match('namespace (JetSpan|InSpanMod)',l):
            ns='SeamAI.'+l.split()[-1]+'.'
        if re.match('end (JetSpan|InSpanMod)',l):
            ns='SeamAI.'
        if re.match('(?:lemma|theorem) ',l):
            expected.add(ns+l.split()[1])
queries = set(re.findall(r'^#print axioms (.+)$',Path('CheckAI.lean').read_text(),re.M))
assert queries==expected, queries^expected
principal={'SeamAI.'+t for t in ('lambert_moments_algebraic_independent','lacPQR_algebraic_independent',
    'signs_algebraic_independent','floor_all','floor_PQR','floor_signs_control')}
assert principal<=expected
s=Path("logs/check-ai.log").read_text()
if re.search(r'\b(?:warning|error):|sorryAx',s): raise SystemExit("Diagnostics found")
reports=re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]",s,re.M)
allowed={'propext','Classical.choice','Quot.sound'}
found=set()
for name, deps in reports:
    used={t.strip() for t in deps.split(',')}
    if used-allowed or (name in principal and allowed!=used):
        raise SystemExit(f"Unexpected dependencies: {name} {used}")
    found.add(name)
found.update(re.findall(r"^'(.+)' does not depend on any axioms",s,re.M))
assert expected==found, expected^found
print("AI public theorem/lemma queries verified:",len(found))
print("Axioms restricted to propext, Classical.choice, Quot.sound.")
print("Main statements and closed instances:",*sorted(principal),sep="\n")
