"""Check the two local phase formulas of Arithmetic Localization §4 over Z.

Values are exponents of roots of unity. An orbit with nonzero phase
increment sums to zero by the finite geometric series identity. This
checks the sign and precision conventions independently of Lean.
"""
from math import gcd


def valuation(n, p):
    assert n != 0
    a = 0
    while n % p == 0:
        a += 1
        n //= p
    return a


def character(p, r):
    """Return a primitive multiplicative character with its exponent modulus."""
    modulus = p**r
    phi = modulus - modulus // p
    # The small examples use 2 at odd primes and the subgroup generated
    # by 5 at 2. In the latter case give -1 the value 1.
    gen, order = (5, phi // 2) if p == 2 else (2, phi)
    table = {}
    x = 1
    for j in range(order):
        assert x not in table
        table[x] = j
        if p == 2:
            table[-x % modulus] = j
        x = gen * x % modulus
    assert x == 1 and len(table) == phi
    assert table[1 + p**(r - 1)] != 0
    return table, order


def check(p, r, shifts, coeff, t):
    """Use t = 0 for a signed product and t > 0 for an additive phase."""
    m = r // 2
    modulus, step, length = p**r, p**(r - m), p**m
    assert shifts[0] == 0 and len(shifts) == len(coeff) >= 2
    derivative = tuple(-t*c if t else c for c in coeff)
    a = valuation(derivative[0], p)
    b = max(valuation(s, p) for s in shifts[1:])
    degree = (len(shifts) - 1) * (t + 1)
    assert a + degree*b < (m + 1) // 2
    precision = (m - 1) // (2 * degree) + 1

    if t:
        order, increment = modulus, step

        def phase(x):
            return sum(c * pow(x+s, -t, modulus)
                       for s, c in zip(shifts, coeff)) % order
    else:
        assert all(c in (-1, 1) for c in coeff)
        table, order = character(p, r)
        increment = table[1 + step]

        def phase(x):
            return sum(c * table[(x+s) % modulus]
                       for s, c in zip(shifts, coeff)) % order

    assert order // gcd(increment, order) == length
    survivors = []
    for x in range(step):
        if any((x+s) % p == 0 for s in shifts):
            continue
        slope = sum(w * pow(x+s, -t-1, length)
                    for s, w in zip(shifts, derivative)) % length
        base = phase(x)
        delta = increment * slope % order
        for h in range(length):
            assert phase(x + h*step) == (base + h*delta) % order
        assert length * delta % order == 0
        if delta == 0:
            survivors.append(x)
    assert len({x % (p**precision) for x in survivors}) <= degree
    assert len(survivors) * length * p**precision <= degree * modulus
    if (p, r, shifts) == (3, 6, (0, 1)):
        # Both derivatives vanish exactly at 2x + 1 = 0 modulo 27.
        assert survivors == [13]
    return len(survivors)


if __name__ == "__main__":
    cases = [
        (2, 11, (0, 2), (1, 1), 0),
        (2, 11, (0, 2), (1, -1), 1),
        (3, 6, (0, 1), (1, 1), 0),
        (3, 6, (0, 1), (1, -1), 1),
        (3, 7, (0, 1), (1, -1), 3),
        (3, 10, (0, 3), (1, -1), 0),
        (3, 10, (0, 3), (1, -1), 1),
        (5, 5, (0, 1, 2), (1, -1, 1), 0),
        (5, 5, (0, 1, 2), (1, -1, 1), 2),
    ]
    observed = [check(*case) for case in cases]
    assert observed == [4, 8, 1, 1, 9, 0, 0, 10, 0]
    print("Stationary orbits for the two local phases", observed)
