"""Independent reconstruction of Arithmetic localization §13 (Python 3.9+).

No floating point or third-party modules. Gaussian integers use pairs of
ordinary integers. For each denominator we keep just one associate.
"""
from itertools import combinations_with_replacement
from math import prod

LIMIT = 20000
P = 31


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def size(x, gaussian):
    a, b = x
    return a*a+b*b if gaussian else abs(a)


def factors(gaussian):
    if gaussian:
        return [(1, 1), (2, 1), (2, -1), (3, 0), (3, 2), (3, -2),
                (4, 1), (4, -1)]
    return [(p, 0) for p in (2, 3, 5, 7, 11, 13, 17, 19)]


def enumerate_smooth(gaussian):
    primes = factors(gaussian)

    def visit(i, z, powers):
        if i == len(primes):
            yield z, powers
            return
        e = 0
        while size(z, gaussian) <= LIMIT:
            yield from visit(i+1, z, powers+(e,))
            z = mul(z, primes[i])
            e += 1

    return dict(visit(0, (1, 0), ()))


def arguments(gaussian):
    den = enumerate_smooth(gaussian)
    units = [(1, 0), (-1, 0), (0, 1), (0, -1)] if gaussian else [(1, 0)]
    all_values = {mul(u, z): e for z, e in den.items() for u in units}
    assert len(all_values) == len(den) * len(units)
    for (c, d), w in den.items():
        for (a, b), v in all_values.items():
            # |x - 1/2| < 1/4 after clearing |c+id|^2.
            if 4*((2*a-c)**2+(2*b-d)**2) >= c*c+d*d:
                continue
            t = all_values.get((c-a, d-b))
            if t is None or any(i and j for i, j in zip(v, w)):
                continue
            yield tuple(i-j for i, j in zip(v+t, w+w))


def rank(points):
    mons = [m for k in range(4)
            for m in combinations_with_replacement(range(16), k)]
    # Twelve bits per residue. The largest input to fold is 30+30*30.
    # Fold at bit 5 using 32 = 1 mod 31. The folded value is at most 60.
    # Its sum with one has bit 5 set exactly when it needs a subtraction.
    stride = 12
    ones = ((1 << (stride*len(mons))) - 1) // ((1 << stride) - 1)
    mask = P*ones

    def fold(x):
        y = (x & mask) + ((x >> 5) & mask)
        return y - P*(((y + ones) >> 5) & ones)

    for t in range(931):
        assert fold(t*ones) == (t % P)*ones
    pivots = {}
    for row in points:
        assert all(row[i]*row[i+8]*(row[i]-row[i+8]) == 0 for i in range(8))
        acc = 0
        for m in reversed(mons):
            acc = (acc << stride) + prod(row[i] for i in m) % P
        while acc:
            j = ((acc & -acc).bit_length()-1) // stride
            a = (acc >> (stride*j)) & P
            if j not in pivots:
                pivots[j] = fold(pow(a, -1, P)*acc)
                break
            acc = fold(acc + (P-a)*pivots[j])
    return len(mons), len(pivots)


if __name__ == "__main__":
    for field, gaussian, expected in [("Q", False, 1815), ("Q(i)", True, 1253)]:
        xs = list(arguments(gaussian))
        cols, r = rank(xs)
        print(field, "arguments", len(xs), "columns", cols, "rank mod 31", r, flush=True)
        assert len(xs) == expected and cols == 969 and r == cols-8
