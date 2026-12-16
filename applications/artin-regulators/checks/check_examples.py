"""Check the supplied outputs and connect the interval precision to Lean."""
from fractions import Fraction
from pathlib import Path
import contextlib
import io
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
EXPT = HERE / "paper" / "expt"


def example(name, *args):
    out = subprocess.check_output([sys.executable, "-I", EXPT / name, *args], text=True)
    return " ".join((name, *args)) + "\n" + out


def intervals():
    # Use the actual intervals, before rounding to the printed 12 places.
    with contextlib.redirect_stdout(io.StringIO()):
        data = runpy.run_path(str(EXPT / "certify.py"), run_name="__main__")
    lean = (HERE / "Lean" / "ArtinQuintic.lean").read_text(encoding="utf-8")
    for k in "abcd":
        lo, hi = data[k].report(15)[1:-1].split(", ")
        assert data[k].inside(Fraction(lo), Fraction(hi))
        assert f"{lo} ≤ {k} ∧ {k} ≤ {hi}" in lean
    lo, hi = "8.289591914000", "8.289591914001"
    assert data["det"].inside(Fraction(lo), Fraction(hi))
    assert f"{lo} < a*d-b*c ∧ a*d-b*c < {hi}" in lean
    print("The four 15-place inputs match Lean. The determinant satisfies both strict bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    intervals()
    result = "".join(example(s + ".py") for s in ("certify", "recurrence", "coordinates"))
    result += example("s5.py", "21000")
    assert result == (EXPT / "results.txt").read_text(encoding="utf-8")
    print("All four Artin outputs match. The L-value calculation is numerical.")
