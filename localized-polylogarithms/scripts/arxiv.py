"""Build a deterministic arXiv source ZIP. Use a clean checkout with Python 3.9+."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import json
import re
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
target = Path(sys.argv[1]) if len(sys.argv) == 2 else root / "Huo-arXiv.zip"
if len(sys.argv) > 2 or target.suffix.lower() != ".zip":
    raise SystemExit("Usage: python3 scripts/arxiv.py [output.zip]")
manifest = root / "Lean" / "SHA256SUMS"
config = {"spec_version": 1, "process": {"compiler": "xelatex"},
          "sources": [{"filename": "main.tex", "usage": "toplevel"}]}
files = {"main.tex": (root / "Paper" / "main.tex").read_bytes(),
         "00README.json": (json.dumps(config, indent=2) + "\n").encode(),
         "anc/Lean/SHA256SUMS": manifest.read_bytes()}
for line in manifest.read_text(encoding="utf-8").splitlines():
    digest, name = line.split(None, 1)
    rel = PurePosixPath(name)
    if rel.is_absolute() or ".." in rel.parts:
        raise SystemExit(f"Unexpected path {rel}")
    payload = (root / "Lean" / rel).read_bytes()
    if sha256(payload).hexdigest() != digest:
        raise SystemExit(f"Hash mismatch in the original snapshot for {rel}")
    files["anc/Lean/" + str(rel)] = payload
for name in ("CycleComparison", "DepthFromTwoTests", "HodgeDescent"):
    for rel in (name + ".lean", "Checks/" + name + ".txt"):
        files["anc/" + rel] = (root / rel).read_bytes()
for rel in ("verify.sh", "scripts/supplements.py", "scripts/coefficients.py"):
    files["anc/" + rel] = (root / rel).read_bytes()
files["anc/README.md"] = (root / "LEAN.md").read_bytes()
if len(files) != 990 or sum(s.endswith(".tex") for s in files) != 1:
    raise SystemExit("Unexpected archive inventory")
for name in files:
    if not all(re.fullmatch(r"[A-Za-z0-9_+,=-][A-Za-z0-9_.,+=-]*", c)
               for c in PurePosixPath(name).parts):
        raise SystemExit(f"Unexpected arXiv filename {name}")
with ZipFile(target, "x") as archive:
    for name, data in sorted(files.items()):
        info = ZipInfo(name, (2026, 12, 15, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compress_type=ZIP_DEFLATED)
with ZipFile(target) as archive:
    if archive.testzip() or any(archive.read(n) != b for n, b in files.items()):
        raise SystemExit("Archive comparison failed")
print(f"Checked {len(files)} source and ancillary files in {target}")
print("SHA-256", sha256(target.read_bytes()).hexdigest())
