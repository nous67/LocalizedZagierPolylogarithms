"""Run after stages/TraceResults.lean to compare the selected declarations."""
import sys
from pathlib import Path
from count_lines import describe, project
root=Path(__file__).parent
deps={tag:set() for tag in ["Zagier","Goncharov","Joint","Paired",'Regulator','Depth','Aligned','Decomposition','Skew','Full']}
trace = Path(sys.argv[1]) if len(sys.argv)>1 else root/"result-dependencies.tsv"
for line in trace.read_text().splitlines():
    tag,mod,name=line.split("\t",2)
    deps[tag].add((mod,name))
a,b,c,d,*extra=deps.values()
for tag,rows in list(deps.items())+[("Shared",a&b),("Combined",a|b),("Joint and paired",c|d)]:
    modules={m for m,n in rows}
    files=[p for p in project if p.stem in modules]
    assert len(files)==len(modules) and rows
    print(f"{tag} | {len(rows):,} distinct project declarations")
    describe(tag+" whole files containing a dependency", files)
print(f"Raw project size in bytes (top-level Lean sources) | {sum(p.stat().st_size for p in project):,}")
print("Whole files include unused declarations, comments and verification commands. Imported Mathlib source is excluded.")

