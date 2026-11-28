#!/usr/bin/env python3
"""Check the theorem coverage ledger against the axiom audit, and the sources for
unfinished proofs and project axioms.

Fails (exit 1) if
  * a Lean source contains `sorry`, `admit`, an `axiom` declaration, `native_decide`,
    or an `implemented_by` / `extern` / `unsafe` escape hatch;
  * a name in docs/theorem-coverage.md is missing from LeanSymbolEmergence/Axioms.lean,
    or the audit lists a name the ledger does not;
  * an audited theorem depends on an axiom other than propext, Classical.choice,
    Quot.sound;
  * a ledger row has an unknown status, or a row marked Complete / Counterexample in a
    table with a "Lean theorem" column names no Lean theorem;
  * the library root imports Examples or the audit.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER = ROOT / "docs" / "theorem-coverage.md"
AUDIT = ROOT / "LeanSymbolEmergence" / "Axioms.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STATUSES = ("Not Started", "Partial", "Complete", "Counterexample", "Blocked")

errors = []


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--.*", "", src)


sources = [ROOT / "LeanSymbolEmergence.lean", *sorted((ROOT / "LeanSymbolEmergence").rglob("*.lean"))]
for path in sources:
    code = strip_comments(path.read_text())
    rel = path.relative_to(ROOT)
    for pat, what in [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*((private|protected|noncomputable|unsafe)\s+)*axiom\s", "axiom declaration"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bimplemented_by\b|@\[extern|\bunsafe\b", "escape hatch"),
    ]:
        if re.search(pat, code, flags=re.M):
            errors.append(f"{rel}: contains {what}")

root_src = strip_comments((ROOT / "LeanSymbolEmergence.lean").read_text())
if re.search(r"^import .*\.(Examples|Axioms)\b", root_src, flags=re.M):
    errors.append("LeanSymbolEmergence.lean imports Examples or Axioms")
on_disk = {".".join(p.relative_to(ROOT).with_suffix("").parts)
           for p in (ROOT / "LeanSymbolEmergence").rglob("*.lean")}
on_disk = {m for m in on_disk if ".Examples." not in m and not m.endswith(".Axioms")}
imported = set(re.findall(r"^import (\S+)", root_src, flags=re.M))
for m in sorted(on_disk - imported):
    errors.append(f"{m} is not imported by LeanSymbolEmergence.lean")

ledger = LEDGER.read_text()
ledger_names = set(re.findall(r"`(SymbolEmergence\.[\w.']+)`", ledger))
audit = AUDIT.read_text()
audited = set(re.findall(r"^#print axioms (\S+)", audit, flags=re.M))
for n in sorted(ledger_names - audited):
    errors.append(f"ledger name not audited: {n} (run `make audit-regen`)")
for n in sorted(audited - ledger_names):
    errors.append(f"audited name not in ledger: {n}")

for m in re.finditer(r"/-- info: '([^']+)' (.*?) -/", audit, flags=re.S):
    name, rest = m.group(1), " ".join(m.group(2).split())
    if rest.startswith("does not depend on any axioms"):
        continue
    lst = re.search(r"depends on axioms: \[(.*)\]", rest)
    if not lst:
        errors.append(f"cannot parse audit entry for {name}: {rest}")
        continue
    for ax in (a.strip() for a in lst.group(1).split(",")):
        if ax not in ALLOWED:
            errors.append(f"{name} depends on non-standard axiom {ax}")

counts = {s: 0 for s in STATUSES}
header = None
for line in ledger.splitlines():
    if not line.startswith("|"):
        header = None
        continue
    cells = [c.strip() for c in line.strip().strip("|").split("|")]
    if header is None:
        header = cells
        continue
    if set(cells[0]) <= set("-: "):
        continue
    row = dict(zip(header, cells))
    status = row.get("Status", "")
    base = status.split(" (")[0]
    if base not in STATUSES:
        errors.append(f"row {cells[0]}: unknown status {status!r}")
        continue
    counts[base] += 1
    if "Lean theorem" in row and base in ("Complete", "Counterexample"):
        if "SymbolEmergence." not in row["Lean theorem"] and "Examples" not in row["Lean theorem"]:
            errors.append(f"row {cells[0]}: status {base} but no Lean theorem named")

if errors:
    print("\n".join(errors))
    sys.exit(1)
total = sum(counts.values())
print(f"ledger ok: {len(ledger_names)} audited theorems, {total} rows: "
      + ", ".join(f"{k} {v}" for k, v in counts.items()))
