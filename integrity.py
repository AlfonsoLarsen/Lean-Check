#!/usr/bin/env python3
"""Offline consistency check of all distributed files, including the Lean inventory."""
from pathlib import Path
import hashlib
import sys

root = Path(__file__).resolve().parent
checks = {}
for row in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
    digest, name = row.split("  ", 1)
    if name in checks or not (root / name).resolve().is_relative_to(root):
        sys.exit(f"Invalid path in manifest: {name}")
    checks[name] = digest

errors = []
for name, expected in checks.items():
    path = root / name
    if not path.is_file():
        errors.append(f"Missing: {name}")
    elif hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        errors.append(f"Changed: {name}")

for path in (root / "notes").rglob("*.lean"):
    name = path.relative_to(root)
    # The Note XII verifier writes a temporary Lean driver from the audited roots.
    if name.as_posix() == "notes/12/local-checks/Audit.lean":
        roots = (root / "notes/12/audit/roots.txt").read_text(encoding="utf-8").splitlines()
        driver = "import PolySeam\n" + "".join(f"#print axioms {r}\n" for r in roots)
        if path.read_bytes() == driver.encode("utf-8"):
            continue
    if ".lake" not in name.parts and name.as_posix() not in checks:
        errors.append(f"Unexpected Lean file: {name}")
if errors:
    sys.exit("\n".join(errors))
print(f"PASS: {len(checks)} files, {sum(f.endswith('.lean') for f in checks)} Lean sources. Integrity only.")
