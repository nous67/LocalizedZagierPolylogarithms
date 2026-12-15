"""Independent exact check for the binary alphabet in weight five.

The labels are a,b. In constants we use z=[1]_3. We evaluate on all
tensors before quotienting and include every shuffle with multiplicity.
Only the Python 3 standard library is used.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

def words(n):
    return [''.join(t) for t in product('ab', repeat=n)]

def shuffle(u, v):
    if not u or not v:
        yield u + v
    else:
        for x in shuffle(u[1:], v):
            yield u[0] + x
        for x in shuffle(u, v[1:]):
            yield v[0] + x

def shuffles(n):
    for j in range(1, n):
        for u in words(j):
            for v in words(n - j):
                s = Counter(shuffle(u, v))
                yield [s[w] for w in words(n)]

def rank(rows):
    pivots = {}
    for row in rows:
        r = list(map(Fraction, row))
        for j, c in enumerate(r):
            if not c:
                continue
            if j not in pivots:
                pivots[j] = [x/c for x in r]
                break
            r[:] = [x-c*y for x, y in zip(r, pivots[j])]
    return len(pivots)

def wedge(w):
    return {'ab': 1, 'ba': -1}.get(w, 0)

def triple(w):
    return ({'aab':1, 'aba':-2, 'baa':1}.get(w, 0),
            {'bba':1, 'bab':-2, 'abb':1}.get(w, 0))

def cor3(w):
    # Scale a,b to 0,1. Cyclic classes aabb and abab have values -z,2z.
    if w.count('a') != 2:
        return 0
    return 2 if w[0] == w[2] else -1

def delta(w):
    return tuple(wedge(w[:2])*x - wedge(w[3:])*y
                 for x,y in zip(triple(w[2:]),triple(w[:3])))

def o3(w):
    return sum(cor3(w[j:j+4]) * (wedge(w[:j+1]+w[j+4:]) -
                                    wedge(w[:j]+w[j+3:])) for j in [0,1])

def obs(w):
    x,y = delta(w)
    return [-x,y,o3(w)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def probes(tail):
    br = Counter({'ba':1,'ab':-1})
    for x in tail:
        new = Counter()
        for s, m in br.items():
            new[s+x] += m
            new[x+s] -= m
        br = new
    return [br[w] for w in words(5)]

def symbol(q, p):
    return [-q.get(w[0],0)*prod(p.get(x,0) for x in w[1:]) for w in words(5)]

def verify():
    for n, dim in [(2,1),(3,2),(5,6)]:
        assert rank(shuffles(n)) == 2**n-dim
    for s in shuffles(2):
        assert dot(s, map(wedge,words(2))) == 0
    for s in shuffles(3):
        assert all(dot(s,col) == 0 for col in zip(*map(triple,words(3))))
    for s in shuffles(3):
        for x in 'ab':
            assert dot(s,[cor3(x+w) for w in words(3)]) == 0
    S = list(shuffles(5))
    O = list(zip(*map(obs,words(5))))
    P = [probes(t) for t in ['aaa','bbb','aab']]
    assert all(dot(s,o) == 0 for o in O+P for s in S)
    lifts = [symbol({'b':1},{'a':1}), symbol({'a':1},{'b':1}),
             symbol({'b':-1},{'a':1,'b':-1})]
    assert all(dot(u,o) == 0 for u in lifts for o in O)
    assert [[dot(u,p) for p in P] for u in lifts] == [[-1,0,0],[0,1,0],[1,-1,-1]]
    assert obs('aabab')[:2] == [1,0] and obs('bbaba')[:2] == [0,1]
    assert obs('aaabb') == [0,0,1]
    assert rank(O) == 3 and rank(S) == 26 and rank(S+lifts) == 29
    print('32 binary words,',len(S),'shuffles with multiplicity')
    print('shuffle rank 26, quotient dimension 6, obstruction rank 3')
    print('shuffle space plus three classical symbols = preimage of kernel, dimension 29')
    print('probes, signs and obstruction witnesses verified over Q')
if __name__ == '__main__':
    verify()
