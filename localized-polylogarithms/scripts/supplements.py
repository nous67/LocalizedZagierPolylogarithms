"""Validate the saved supplement logs. This check does not run Lean."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
total = 0
for name, count in {"CycleComparison": 5, "DepthFromTwoTests": 5, "HodgeDescent": 13}.items():
    source = (root / (name + ".lean")).read_text(encoding="utf-8")
    queries = re.findall(r"^#print axioms (\S+)$", source, re.M)
    lines = (root / "Checks" / (name + ".txt")).read_text(encoding="utf-8").splitlines()
    if len(queries) != count or len(lines) != count:
        raise SystemExit(f"Unexpected report count for {name}")
    for q, line in zip(queries, lines):
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        if not m or not (m[1] == q or m[1].endswith("." + q)):
            raise SystemExit(f"Unmatched query for {name}.{q}")
        if set(m[2].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axioms for {name}.{q}")
        total += 1
print(f"{total} saved axiom reports matched across three supplements.")
