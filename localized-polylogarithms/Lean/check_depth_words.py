"""Check the signed word formula in Section 5 of Sifted-Weights.

Compare cyclic cuts of W with the expansion of ordered binary brackets for
all depths 1 through 6 and weights max(2, depth) through 14. Compare signed
terms before cancellation, retaining multiplicities. The computation uses
the published depth bounds and formal, distinct vertex labels. It tests
finite combinatorics only and cannot establish simultaneous generation or
the general theorem. Run with Python 3.9 or later, with assertions enabled.
"""

from functools import cache

LEAF = 1
ZERO = -1  # Nonnegative indices denote the nonzero vertices b_0, ..., b_k.


@cache
def trees(k):
    if k == 1:
        return (LEAF,)
    return tuple((a, b) for i in range(1, k)
                 for a in trees(i) for b in trees(k - i))


@cache
def size(t):
    return 1 if t == LEAF else size(t[0]) + size(t[1])


def valid(z, t):
    # Each leaf has weight at least two. A tuple without zeros can first
    # be translated to create one zero and lower the depth bound by one.
    s = len(z) - z.count(ZERO)
    return len(z) - 1 >= 2 * size(t) and s - 1 - (s == len(z)) >= size(t)


@cache
def cuts(z, t):
    """Evaluate the correlator by cyclic cuts in both wedge orientations."""
    if not valid(z, t):
        return ()
    if t == LEAF:
        b = [x for x in z if x != ZERO]
        i = z.index(min(b))
        assert len(b) == 2 and z[(i + 1) % len(z)] == z[i] + 1, z
        # Cor(b_{j-1}, b_j, zeros) gives minus the classical letter.
        return ((-1, ((z[i] + 1, len(z) - 1),)),)
    out = []
    for base in range(len(z)):
        w = z[base:] + z[:base]
        for a in range(2, len(w) - 2):
            x, y = w[:a + 1], w[:1] + w[a + 1:]
            for sign, l, r in ((1, x, y), (-1, y, x)):
                if valid(l, t[0]) and valid(r, t[1]):
                    for m, b in cuts(l, t[0]):
                        for n, c in cuts(r, t[1]):
                            out.append((sign * m * n, b + c))
    return tuple(out)


def words(s, t):
    """Pair an ordered word with a bracket by signed deconcatenation."""
    if t == LEAF:
        yield 1, s
        return
    a, b = size(t[0]), size(t[1])
    for sign, l, r in ((1, s[:a], s[a:]), (-1, s[b:], s[:b])):
        for m, u in words(l, t[0]):
            for n, v in words(r, t[1]):
                yield sign * m * n, u + v


def compositions(k, n, i=1):
    if k == 0:
        if n == 0:
            yield ()
        return
    for p in range(2, n - 2 * k + 3):
        for rest in compositions(k - 1, n - p, i + 1):
            yield ((i, p),) + rest


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    cases = terms = 0
    for k in range(1, 7):
        for n in range(max(2, k), 15):
            z = tuple(range(k + 1)) + (ZERO,) * (n - k)
            for t in trees(k):
                # The outer minus sign is part of the definition of W.
                actual = sorted((-s, w) for s, w in cuts(z, t))
                expected = sorted(term for c in compositions(k, n)
                                  for term in words(c, t))
                assert actual == expected, (n, k, t)
                cases += 1
                terms += len(actual)
    assert (cases, terms) == (623, 75721), (cases, terms)
    print(f"Passed {cases} cases and {terms:,} signed terms per side.")


if __name__ == "__main__":
    main()
