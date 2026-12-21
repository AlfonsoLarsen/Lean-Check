"""Create a standalone Lean file, preserving the scope of every source."""
import re
from pathlib import Path
root=Path(__file__).resolve().parent
modules=[]
def visit(name):
    if name in modules or name=='Mathlib':return
    src=(root/(name+'.lean')).read_text()
    for imp in re.findall(r'^(?:public )?import (\w+)\s*$',src,re.M):visit(imp)
    modules.append(name)
visit("Seam")
out=['module','public import Mathlib','','@[expose] public section','','/-! # Algebraic independence of Champernowne, Besicovitch and Liouville -/']
for m in modules:
    s=(root/(m+'.lean')).read_text()
    s=re.sub(r'^(module|(?:public )?import \w+|@\[expose\] public section)\s*$', '',s,flags=re.M).strip()
    sc='Source'+m
    out+=['','section '+sc,s]
    if 'noncomputable section' in s: out+=['end']
    out+=['end '+sc,'']
(root/'SeamDigits.lean').write_text('\n'.join(out))
