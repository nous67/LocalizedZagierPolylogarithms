"""Extra consistency checks. Use lake build for actual verification."""
from pathlib import Path
import re
here = Path(__file__).resolve().parent
files = {p.stem: p.read_text() for p in here.glob('*.lean')}
declared = set(re.findall(r'"(\w+)"',(here/'lakefile.toml').read_text().split('roots = ')[1]))
assert declared == set(files), (declared.symmetric_difference(files))
graph = {n: set(re.findall(r'^import (\w+)', s, re.M)) & files.keys() for n,s in files.items()}
def closure(name):
    done = set()
    def visit(n):
        if n in done:
            return
        done.add(n)
        for dep in graph[n]:
            visit(dep)
    visit(name)
    return done
assert closure('Continuation') == set(files)
for name, src in files.items():
    assert not re.search(r'\b(sorry|axiom|native_decide|unsafe|extern)\b|^\s*admit\b', src, re.M), name
print(f'{len(files)} local modules, {sum(len(s.splitlines()) for s in files.values())} lines, all included by Continuation.lean.')
print(f"{len(closure('ProductCount'))} local modules in the import closure of ProductCount.lean.")
print("Source text scan passed. This check supplements but does not replace the Lean build.")
