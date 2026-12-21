from pathlib import Path
import re,sys
def require(b,reason):
    if not b:sys.exit(reason)
files=[Path("F.lean"),Path("Verify.lean")]+[p for folder in ["F","AI","Star","Seam","Kepler","V2"] for p in Path(folder).glob("*.lean")]
for p in files:
    text=p.read_text()
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b',text), str(p))
print('Scanned',len(files),'Lean files. No prohibited tokens.')
expected=re.findall(r'^#print axioms (\S+)',Path("Verify.lean").read_text(),re.M)
require(len(expected)==len(set(expected)) and len(expected)==43,'review the declaration list')
log=Path("logs/axioms.log").read_text()
for name in expected:
    pat=re.escape("'"+name+"' depends on axioms:")+r'\s*\[([^\]]*)\]'
    hit=re.search(pat,log)
    require(bool(hit),f"missing {name}")
    ax=set(i.strip() for i in hit[1].split(','))
    require(ax=={'propext','Classical.choice','Quot.sound'}, f"unexpected axioms for {name}: {ax}")
print(len(expected),'declarations. All dependencies use only propext, Classical.choice, Quot.sound.')
