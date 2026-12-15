"""Compare every top-level axiom query with its matching Lean report."""
from pathlib import Path
import re, sys
root = Path(__file__).resolve().parent
log = Path(sys.argv[1] if len(sys.argv) > 1 else root/'verification.log').read_text()
expected = {}
for p in root.glob("*.lean"):
    for line, s in enumerate(p.read_text().splitlines(),1):
        q = re.match(r"^\s*#print axioms (\S+)",s)
        if q:
            expected[(p.stem,line)] = q[1]
found = set()
names = set()
reports = re.compile(r"^info: (\w+)\.lean:(\d+):\d+: '(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
for mod, line, name, axioms in reports.findall(log):
    key = (mod,int(line))
    assert key not in found, ('duplicate report',key)
    q = expected[key]
    assert q == name or name.endswith('.'+q), (key,q,name)
    assert (set(re.split(r',\s*',axioms.strip())) if axioms else set()) <= {'propext','Classical.choice','Quot.sound'}, (key,name,axioms)
    found.add(key)
    names.add(name)
assert expected and found == set(expected), ('missing reports', set(expected)-found)
assert 'Build completed successfully' in log and 'sorryAx' not in log
assert not re.search(r"^(warning|error):",log,re.M), 'see build diagnostics'
print(f'All {len(found):,} queries matched for {len(names):,} distinct declarations. Only standard axioms appeared.')
print('This checks the log. Run lake build to verify the source with Lean.')
