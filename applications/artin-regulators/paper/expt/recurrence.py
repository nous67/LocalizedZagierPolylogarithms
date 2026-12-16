"""Exact quintic check of the continued-fraction construction.
All polynomials have coefficients in ascending order. Only Python 3 is needed.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use Python without -O so that the checks run.")

def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p

def add(p, q, s=1):
    a = list(p) + [Q(0)] * max(0, len(q) - len(p))
    for j, v in enumerate(q):
        a[j] += s * v
    return trim(a)

def step_coefficients(P, R):
    """Find c_j backwards, or discard a trial numerator R."""
    N = 2 * len(P) - 1
    coeff = {}
    for j in range(N, 2, -1):
        diff = add(P, R, -1)
        if len(diff) < 2 or not diff[1]:
            return None
        assert diff[0] == 0
        coeff[j] = diff[1]
        P, R = R, [v / diff[1] for v in diff[1:]]
    assert P == R == [1]
    return coeff

def run(P):
    N = 2 * len(P) - 1
    for tail in product((0,1,-1,2,-2), repeat=len(P)-2):
        R = trim([Q(1)] + list(map(Q, tail)))
        c = step_coefficients(P, R)
        if c:
            break
    else:
        raise ValueError("Increase the trial coefficient range.")
    for first in range(1,2*N+3):
        r = {1: Q(1), 2: Q(first)}
        for j in range(3,N+1):
            t = r[j-1]
            r[j] = t / (c[j] * (1 + t)) - 1
            if r[j] in (0,-1):
                break
        else:
            break
    else:
        raise ArithmeticError("No admissible starting ratio")
    # Use a=1+z in the projective transformations, beginning at x_0=0.
    A, B = [Q(0)], [Q(1)]
    norm, m = Q(1), 0
    for j in range(1,N+1):
        T = add(B,A,r[j])
        A,B = T,add(T,[Q(0)]+A,r[j])
        if j > 1:
            norm *= 1+r[j]
        m = (1 if r[j] > 0 else -1)*m-1
        assert (m-j) % 2 == 0
    assert [a/norm for a in A] == P
    assert m != 0
    print("P =", list(map(str,P)))
    print("Q =", list(map(str,R)))
    print("c =", [str(c[j]) for j in sorted(c)])
    print("r =", [str(r[j]) for j in sorted(r)])
    print("Verified A_N / normalization = P, N =", N, "and m_N =",m)

if __name__ == "__main__":
    # P(z) = -((1+z)^5-(1+z)-1), so P(a-1)=0.
    run(list(map(Q,[1,-4,-10,-10,-5,-1])))

