"""Count the Lean project. Only top-level project modules enter the build."""
from pathlib import Path
import re
from collections import Counter

def classify(source):
    counts = Counter()
    depth = 0
    string = False
    for line in source.splitlines():
        seen = False
        pos = 0
        while pos < len(line):
            if depth:
                if line.startswith('/-',pos):
                    depth += 1
                    pos += 2
                elif line.startswith('-/',pos):
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
            elif string:
                seen = True
                if line[pos] == '"':
                    string = False
                pos += 2 if line[pos] == '\\' else 1
            elif line.startswith('--',pos):
                break
            elif line.startswith('/-',pos):
                pos += 2
                depth = 1
            else:
                seen |= not line[pos].isspace()
                string = line[pos] == '"'
                pos += 1
        counts['total'] += 1
        if not line.strip():
            counts['blank'] += 1
        elif not seen:
            counts['comment'] += 1
        else:
            counts['source'] += 1
            if re.match(r'^\s*#print axioms\b',line):
                counts['print'] += 1
            if re.match(r'^\s*import\b',line):
                counts['import'] += 1
    assert not depth and not string
    return counts

def describe(name, paths):
    counts = Counter()
    for path in paths:
        counts.update(classify(path.read_text()))
    assert counts['total'] == counts['source'] + counts['comment'] + counts['blank']
    print(f"{name} | {len(paths):,} modules | {counts['total']:,} physical lines | "
          f"{counts['source']:,} lines of source | {counts['blank']:,} blank | "
          f"{counts['comment']:,} comment only | {counts['import']:,} imports | "
          f"{counts['print']:,} axiom commands")

root = Path(__file__).parent
project = sorted(root.glob("*.lean"))
describe("Project",project)
describe("Goncharov prefix", [p for p in project if p.name.startswith("Goncharov")])
describe("Zagier prefix", [p for p in project if p.name.startswith("Zagier")])

