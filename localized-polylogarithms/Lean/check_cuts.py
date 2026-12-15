"""Bounded exact check of the consecutive-zero formula in Sifted-Count.

Uses the cyclic cut rule (12) of arXiv:2411.15071. Left and right hand
sides are compared as signed integer coefficient maps on ordered tree
leaves. Nonzero positions are indexed by 0,...,k. -1 denotes a zero.
No floating-point evaluation of periods or conjectural spanning is used.
"""
from functools import lru_cache
from collections import Counter
from itertools import product
from math import comb

@lru_cache(None)
def trees(k):
    if k == 1:
        return (1,)
    return tuple((a,b) for j in range(1,k)
                 for a in trees(j) for b in trees(k-j))

@lru_cache(None)
def leaves(t):
    return 1 if t == 1 else sum(map(leaves,t))

def nonzero(c):
    return sum(x != -1 for x in c)

def live(c, t):
    # Every leaf must have weight >= 2 and at least two nonzero entries.
    # A cut duplicates at most one nonzero vertex.
    return len(c)-1 >= 2*leaves(t) and nonzero(c) >= leaves(t)+1

@lru_cache(None)
def cut(c,t):
    """Pair Cor(c) with a bracket tree, antisymmetrizing at every node."""
    out = Counter()
    if not live(c,t):
        return out
    assert nonzero(c) == leaves(t)+1
    n = len(c)-1
    if t==1:
        # Two adjacent nonzeros identify Cor(b_i,b_{i+1},0,...)
        # with minus the classical symbol at b_i/b_{i+1}.
        r = [j for j in range(n+1) if c[j]!=-1 and c[(j+1)%(n+1)]!=-1]
        assert len(r)==1
        i = r[0]
        out[((c[i],c[(i+1)%(n+1)],n),)] = -1
        return out
    for base in range(n+1):
        d = c[base:]+c[:base]
        for s in range(2,n-1):
            a,b = d[:s+1], d[:1]+d[s+1:]
            for l,r,sign in ((a,b,1),(b,a,-1)):
                if not live(l,t[0]) or not live(r,t[1]):
                    continue
                for p,u in cut(l,t[0]).items():
                    for q,v in cut(r,t[1]).items():
                        out[p+q] += sign*u*v
    return out

@lru_cache(None)
def bracket(t,start):
    """Free tensor algebra commutator expansion with numbered leaves."""
    if t==1:
        return {(start,):1}
    ans=Counter()
    for a,u in bracket(t[0],start).items():
        for b,v in bracket(t[1],start+leaves(t[0])).items():
            ans[a+b] += u*v
            ans[b+a] -= u*v
    return ans

def compositions(n,k):
    if k==1:
        if n>=2:
            yield (n,)
    else:
        for j in range(2,n-2*(k-1)+1):
            for tail in compositions(n-j,k-1):
                yield (j,)+tail

def words(n,t):
    k=leaves(t)
    ans=Counter()
    for comp in compositions(n,k):
        for p,s in bracket(t,0).items():
            seq=[None]*k
            for i,leaf in enumerate(p):
                seq[leaf]=(i,i+1,comp[i])
            ans[tuple(seq)] += s
    return ans

def main():
    cases=entries=empty=0
    for n in range(2,15):
        for k in range(1,min(n,7)+1):
            assert len(trees(k)) == comb(2*k-2,k-1)//k
            c=tuple(range(k+1))+(-1,)*(n-k)
            for t in trees(k):
                # W is minus Cor.
                lhs={a:-v for a,v in cut(c,t).items() if v}
                rhs={a:v for a,v in words(n,t).items() if v}
                assert lhs==rhs,(n,k,t)
                assert len(lhs)==(comb(n-k-1,k-1)*2**(k-1) if n>=2*k else 0)
                cases+=1
                if not lhs: empty+=1
                entries+=len(lhs)
            cut.cache_clear()
    print("Cyclic cuts vs. free Lie brackets, weights 2 through 14, lengths up to 7")
    print(f"{cases} ordered tree comparisons, {empty} forced-zero cases")
    print(f"{entries} nonzero signed coefficients agree over the integers")
    print("Inputs include the correlator cut rule, vanishing with fewer than two")
    print("nonzero entries, cyclicity, scaling and the classical symbol convention.")
    print("No test of arithmetic restriction or period realization is made here.")

if __name__=='__main__':
    main()
