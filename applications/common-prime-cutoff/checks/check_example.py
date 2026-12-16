"""Run the unmodified cutoff experiment and check the full transcript."""
from pathlib import Path
import subprocess
import sys

paper = Path(__file__).resolve().parents[1] / "paper"
got = subprocess.check_output([sys.executable, "-I", paper / "verify.py"], text=True)
if got != (paper / "expected-output.txt").read_text(encoding="utf-8"):
    raise SystemExit("Cutoff transcript differs from expected-output.txt")
print(got, end="")
