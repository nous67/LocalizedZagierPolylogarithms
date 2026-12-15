"""Exact finite check of Appendix B. No external packages or floating point."""
from fractions import Fraction
from math import comb, factorial


def check(stop=128):
    count = 0
    inverse_b = [Fraction((-2)**j, factorial(j + 1)) for j in range(stop)]
    for n in range(2, stop + 1):
        w = [Fraction(comb(2*n - 2 - j, n - 1) * 2**j, factorial(j))
             for j in range(n)]
        values = []
        for a in range(n):
            left = sum(w[j] * inverse_b[a-j] for j in range(a + 1))
            right = Fraction(2**a * (1 + (-1)**a) * comb(2*n - 3 - a, n - 1),
                             factorial(a + 1))
            if left != right:
                raise SystemExit(f"Mismatch in weight {n}, degree {a}: {left} != {right}")
            values.append(left)
            count += 1
        if n in (4, 6):
            print(f"U_{n}, coefficients for even log powers:",
                  ", ".join(str(v / values[0]) for v in values[::2]))
    print(f"Exact checks passed for {count:,} coefficients in weights 2 through {stop}.")
    print("This tests the polynomial identity in a finite range. See Appendix B for the proof.")


if __name__ == "__main__":
    check()
