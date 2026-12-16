"""Spot checks of the projective coordinate identities and real orders."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so the checks execute.")

def check_projective_maps():
    tests = 0
    for s,t,rho in product(map(Q,range(-3,4)),map(Q,range(-3,4)),
                           [Q(1,2),Q(-1,3),Q(3,2),Q(7,11)]):
        if s==t:
            continue
        alpha = 1/rho
        h = t-alpha*(t-s)
        T = lambda z: alpha*(z-s)/(z-h)
        assert T(s)==0 and T(t)==1
        for z,w in product(map(Q,range(-4,5)), repeat=2):
            if z in (s,h) or w in (s,h):
                continue
            assert 1/T(z)-rho == (1-rho)*(t-s)/(z-s)
            assert (z-h)*(w-s)-(w-h)*(z-s) == (h-s)*(z-w)
            tests += 1
    print("Exact coordinate checks:",tests)

def signed_order_counts(order):
    counts = Counter()
    for neg in product((True,False), repeat=len(order)):
        first = [i for i in reversed(order) if neg[i]]
        second = [i for i in order if not neg[i]]
        counts[tuple(first+second)] += 1
    return counts

def check_orders():
    total = 0
    for size in range(3,10):
        order = list(range(size))
        assert signed_order_counts(order) == signed_order_counts([1,0]+order[2:])
        for k in range(size-1):
            a,b,ap = Q(k),Q(k+1),Q(k+1)+Q(1,4)
            h = a-Q(1,2)
            T = lambda z: 1/(h-z)
            others = [Q(i) for i in order if i != k]
            for keep in product((False,True),repeat=size-1):
                z = [T(w) if flag else Q(0) for flag,w in zip(keep,others)]
                assert all(w>T(ap) or w==T(b) for w in z)
                assert T(a)<T(b)<T(ap)<0
                total += 1
    print("Adjacent-swap checks:",total)

if __name__ == '__main__':
    check_projective_maps()
    check_orders()
