"""Check the localized depth-one ranks through weight 4 for the primes <= 19.

Python 3.9 or later. Standard library only. No floating-point tests.
Run with python3 verify.py. The accompanying note explains the motivic reduction.
"""

from functools import lru_cache, reduce
from itertools import combinations_with_replacement
from math import gcd, comb, prod

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)
S = len(PRIMES)
LIMIT = 361
BITS = 192
B = 1 << BITS
N = 3 * BITS


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def valuations(n):
    out = []
    for p in PRIMES:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append(e)
    return tuple(out) if n == 1 else None


def points():
    val = {i: valuations(i) for i in range(1, LIMIT + 1)}
    for c in range(2, LIMIT + 1):
        if val[c] is None:
            continue
        for a in range(c // 4 + 1, c // 2 + 1):
            if gcd(a, c) != 1 or val[a] is None or val[c-a] is None:
                continue
            for b in ([a] if 2*a == c else [a, c-a]):
                u = tuple(t-z for t, z in zip(val[b], val[c]))
                v = tuple(t-z for t, z in zip(val[c-b], val[c]))
                require(c < 4*b < 3*c, "outside localization interval")
                yield b, c, u, v


def columns(k):
    # In each multiset, choose the least index as first bracket letter.
    for multiset in combinations_with_replacement(range(S), k):
        i = multiset[0]
        for j in sorted(set(multiset) - {i}):
            remaining = list(multiset[1:])
            remaining.remove(j)
            yield i, j, tuple(remaining)


def sparse_row(u, v, cols):
    row = {}
    for h, (i, j, suffix) in enumerate(cols):
        e = (u[i]*v[j] - u[j]*v[i]) * prod(u[t] for t in suffix)
        if e:
            row[h] = e
    return row


def combine(x, y, a, b):
    # Sparse a*x - b*y.
    z = {j: a*v for j, v in x.items()}
    for j, v in y.items():
        value = z.get(j, 0) - b*v
        if value:
            z[j] = value
        else:
            z.pop(j, None)
    return z


def eliminate(rows, dimension):
    # Exact fraction-free row elimination. Keep every operation on the
    # corresponding formal row combination, including gcd simplification.
    pivots, kernel = {}, []
    for index, row in enumerate(rows):
        x, t = row, {index: 1}
        while x:
            j = max(x)
            if j not in pivots:
                pivots[j] = x, t
                break
            y, z = pivots[j]
            d = gcd(y[j], x[j])
            a, b = y[j] // d, x[j] // d
            x = combine(x, y, a, b)
            t = combine(t, z, a, b)
            d = reduce(gcd, t.values(), 0)
            if d > 1:
                require(all(v % d == 0 for v in x.values()), "inexact quotient")
                x = {i: v//d for i, v in x.items()}
                t = {i: v//d for i, v in t.items()}
        else:
            kernel.append(t)
    require(len(pivots) == dimension, "deficient pure logarithm rank")
    return kernel


@lru_cache(None)
def series(a, c):
    # For j=1,2,3 the result is a lower bound for B*Li_j(a/c).
    # Each truncation error is at most 5*N+1 in these integer units.
    require(0 < 4*a < 3*c, "bad series argument")
    t = B
    w1 = w2 = w3 = 0
    for m in range(1, N+1):
        t = (a*t) // c
        w1 += t // m
        w2 += t // (m*m)
        w3 += t // (m*m*m)
    return w1, w2, w3


def trilog_bounds(a, c):
    # Return endpoints enclosing 3*B^3*P_3(x), x=a/c.
    l = series(c-a, c)[0]  # -log(x)
    m, n, k = series(a, c)

    def value(h):
        return 3*B*B*(k+h) + 3*B*(l+h)*(n+h) + (l+h)**2*(m+h)

    return value(0), value(5*N+1)


def mixed_row(rel, data):
    # Use integer center and radius, hence common scale 6*B^3.
    center, radius = [0]*S, [0]*S
    for i, coeff in rel.items():
        a, c, u, _ = data[i]
        lo, hi = trilog_bounds(a, c)
        for j, b in enumerate(u):
            center[j] += (lo+hi)*b*coeff
            radius[j] += (hi-lo)*abs(b*coeff)
    return center, radius


def choose_relations(kernel, data):
    # Candidate selection only. Diagonal dominance below proves the rank.
    pivots, chosen = {}, []
    for rel in kernel:
        row, _ = mixed_row(rel, data)
        for j, w in pivots.items():
            if row[j]:
                row = [w[j]*b-row[j]*e for b, e in zip(row, w)]
                d = reduce(gcd, row, 0)
                if d:
                    row = [y//d for y in row]
        j = next((i for i, e in enumerate(row) if e), None)
        if j is not None:
            pivots[j] = row
            chosen.append(rel)
        if len(chosen) == S:
            return chosen
    raise ArithmeticError("insufficient candidate relations")


def verify_mixed_rank(kernel, data, rows):
    selected = choose_relations(kernel, data)
    for rel in selected:
        # Recheck the full relation against the original integer rows.
        check = {}
        for i, c in rel.items():
            check = combine(check, rows[i], 1, -c)
        require(not check, "invalid logarithmic relation")
    intervals = [mixed_row(rel, data) for rel in selected]
    for j in range(S):
        h = next(i for i in range(j, S) if intervals[i][0][j])
        intervals[j], intervals[h] = intervals[h], intervals[j]
        w, e = intervals[j]
        for i in range(S):
            if i == j:
                continue
            y, d = intervals[i]
            if y[j]:
                g = gcd(w[j], y[j])
                a, b = w[j]//g, y[j]//g
                intervals[i] = (
                    [a*m-b*r for m, r in zip(y, w)],
                    [abs(a)*m+abs(b)*r for m, r in zip(d, e)],
                )
    for i, (v, r) in enumerate(intervals):
        require(all(x == 0 for j, x in enumerate(v) if j != i), "nondiagonal center")
        require(abs(v[i]) > sum(r), "could not certify diagonal dominance")
    return len(selected)


def main():
    require(4*B*3**N < 4**N, "insufficient tail cutoff")
    data = list(points())
    require(len(data) == 729, "unexpected number of arguments")
    print("Primes:", PRIMES)
    print("Reduced arguments in (1/4,3/4) with denominator <= 361:", len(data))
    print("Weight 1: 8 prime logarithms")
    for k in (2, 3, 4):
        cols = list(columns(k))
        require(len(cols) == (k-1)*comb(S+k-2, k), "incorrect column count")
        rows = [sparse_row(u, v, cols) for _, _, u, v in data]
        kernel = eliminate(rows, len(cols))
        extra = 0
        if k == 3:
            i = next(i for i, (a, c, _, _) in enumerate(data) if (a,c) == (1,2))
            require(not rows[i] and trilog_bounds(1,2)[0] > 0, "missing weight 3 direction")
            extra = 1
        if k == 4:
            extra = verify_mixed_rank(kernel, data, rows)
        total = len(cols)+extra
        require(total == {2:28, 3:169, 4:638}[k], "unexpected rank")
        print(f"Weight {k}: {len(cols)} + {extra} = {total} independent columns")
    print("All finite rank checks passed.")


if __name__ == "__main__":
    main()
