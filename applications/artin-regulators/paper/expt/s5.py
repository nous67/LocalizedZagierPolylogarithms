"""Artin L(2) and a regulator of Q[a]/(a^5-a-1) by independent methods.

Python 3.11+, standard library. Use 'python3 s5.py' or 'python3 s5.py 12000'.
The computation is numerical. No interval certification or proof of the
rational constant is implied. See bottom of the file for the normalization.
"""
import sys
from decimal import Decimal as D, getcontext
from math import factorial, isqrt


def constants(prec):
    # Machin's formula.
    def atan_reciprocal(n):
        a = b = D(1) / n
        for i in range(1, prec + 5):
            a /= -n*n
            b += a / (2*i+1)
        return b
    pi = 16*atan_reciprocal(5) - 4*atan_reciprocal(239)
    # The ratio of the harmonic-number and ordinary I_0(2m) sums
    # equals log m + gamma + K_0(2m)/I_0(2m). The last term is O(exp(-4m)).
    m = 3*prec//5 + 8
    a = b = D(1)
    c = h = D(0)
    for i in range(1, 5*m):
        a *= D(m*m)/(i*i)
        b += a
        h += D(1)/i
        c += h*a
    return pi, c/b - D(m).ln()


def splitting(p):
    """Residual degrees in E, each distinct prime counted exactly once."""
    def trim(f):
        while f and f[-1] % p == 0:
            f.pop()
        return f
    def divrem(f, g):
        f = f.copy()
        q = [0]*(len(f)-len(g)+1)
        inv = pow(g[-1], -1, p)
        while len(f) >= len(g):
            k = len(f)-len(g)
            u = q[k] = (f[-1]*inv) % p
            for i, v in enumerate(g):
                f[i+k] = (f[i+k]-u*v) % p
            trim(f)
        return q,f
    def gcd(f,g):
        while g:
            f,g = g,divrem(f,g)[1]
        return f
    def mul(f,g):
        if not f or not g:
            return []
        r = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                r[i+j] += a*b
        return divrem([v % p for v in r],F)[1]
    def frobenius(f):
        y = [1]
        n = p
        while n:
            if n & 1:
                y = mul(y,f)
            f = mul(f,f)
            n >>= 1
        return y
    F = [-1,-1,0,0,0,1]
    if p in (19,151):
        # The discriminant is squarefree. Delete the duplicate factor.
        F = divrem(F,gcd(F,[-1,0,0,0,5]))[0]
    y = [0,1]
    degrees = []
    for i in (1,2):
        y = frobenius(y)
        z = y + [0,0]
        z[1] -= 1
        deg = len(gcd(F,trim(z)))-1
        degrees += [i]*((deg-len(degrees))//i)
    rem = len(F)-1-sum(degrees)
    assert rem == 0 or rem >= 3
    return degrees + ([rem] if rem else [])


def coefficients(N):
    """Dedekind zeta coefficients via Euler factors."""
    a = [1]*(N+1)
    prime = [True]*(N+1)
    for p in range(2,N+1):
        if not prime[p]:
            continue
        pk, powers = p, []
        while pk <= N:
            powers.append(pk)
            pk *= p
        b = [1] + [0]*len(powers)
        for f in splitting(p):
            for i in range(f,len(b)):
                b[i] += b[i-f]
        for k, pk in enumerate(powers,1):
            for n in range(pk,N+1,pk):
                prime[n] = False
                if (n//pk) % p:
                    a[n] *= b[k]
    return a


def mellin_coefficients(K, pi, gamma):
    """Residues of Gamma(s)^2 Gamma(s/2) R(s) x^(-s) at s=-k.
    R(s) = (s-1/2)s(s-1)/((s-2)(s+1)).
    Each residue is x^k times a polynomial of degree at most 2 in log x.
    The simple pole at s=2 (outside this loop) contributes x^(-2).
    """
    H, H2 = [D(0)], [D(0)]
    for j in range(1,K+1):
        H.append(H[-1]+D(1)/j)
        H2.append(H2[-1]+D(1)/(j*j))
    z = pi*pi/6
    for k in range(K+1):
        m = k//2
        # Write the Laurent series as c t^(-r) exp(u t + v t^2 + ...).
        c = D(1)/factorial(k)**2
        r,u,v = 2, 2*(H[k]-gamma), z+H2[k]
        if k%2 == 0:
            c *= D(2*(-1)**m)/factorial(m)
            r += 1
            u += (H[m]-gamma)/2
            v += (z+H2[m])/8
        else:
            c *= pi.sqrt()*(-4)**(m+1)*factorial(m+1)/factorial(2*m+2)
            u += -gamma/2-D(2).ln()+H[k]-H[m]/2
            v += (3*z+4*H2[k]-H2[m])/8
        for b,d in [(D('0.5'),1),(0,1),(1,1),(2,-1),(-1,-1)]:
            t = D(-k)-b
            if t:
                c *= t**d
                u += d/t
                v -= d/(2*t*t)
            else:
                r -= d
        assert r in (2,3)
        if r == 2:
            yield c*u, -c, D(0)
        else:
            yield c*(u*u/2+v), -c*u, c/2


def zeta_E(N, K, pi, gamma):
    # Lambda_E(s)=A^s Gamma(s)^2 Gamma(s/2) zeta_E(s), omitting
    # a constant independent of s. R(1-s)=-R(s), R kills poles at 0,1,
    # and Res R at 2 and -1 equals 1. Shift the integral of Lambda_E R
    # from Re s>2 to its reflection to obtain Lambda_E(2) = sum a_n W(n/A).
    A = D(2869).sqrt()/(4*pi*pi*pi.sqrt())
    polys = list(mellin_coefficients(K,pi,gamma))[::-1]
    total = D(0)
    for n, an in enumerate(coefficients(N)):
        if n == 0 or an == 0:
            continue
        x = D(n)/A
        u = x.ln()
        a = b = c = D(0)
        for a0,b0,c0 in polys:
            a,b,c = a*x+a0, b*x+b0, c*x+c0
        total += an*(1/(x*x)+a+u*(b+u*c))
    return total/(A*A)


class C:
    """Complex Decimal pair."""
    def __init__(self,x,y=0):
        self.x, self.y = D(x),D(y)
    def __add__(self,w):
        if isinstance(w,C):
            return C(self.x+w.x,self.y+w.y)
        return C(self.x+w,self.y)
    def __neg__(self):
        return C(-self.x,-self.y)
    def __sub__(self,w):
        return self+(-w)
    def __rsub__(self,w):
        return -self+w
    def __mul__(self,w):
        if isinstance(w,C):
            return C(self.x*w.x-self.y*w.y,self.x*w.y+self.y*w.x)
        return C(self.x*w,self.y*w)
    def norm2(self):
        return self.x**2+self.y**2
    def inv(self):
        return C(self.x,-self.y)*(1/self.norm2())
    def __pow__(self,n):
        if n < 0:
            return self.inv()**(-n)
        return self*(self**(n-1)) if n else C(1)


def bloch(z):
    if z.norm2()>1:
        return -bloch(z.inv())
    if (1-z).norm2()<z.norm2():
        return -bloch(1-z)
    # Now Re(1-z) > 0. Half-angle reductions accelerate arctan.
    b = -z.y/(1-z.x)
    for _ in range(5):
        b /= 1+(1+b*b).sqrt()
    w = s = b
    for j in range(1,getcontext().prec+10):
        w *= -b*b
        s += w/(2*j+1)
    value = z.norm2().ln()*16*s
    tol = D(10)**(-getcontext().prec+4)
    power = C(1)
    for j in range(1,100000):
        power = power*z
        value += power.y/(j*j)
        if abs(power.x)+abs(power.y)<tol:
            return value
    raise ArithmeticError("dilogarithm did not converge")


def regulator():
    R = []
    for z in [C('0.18','1.08'), C('-0.76','0.35')]:
        for _ in range(10):
            z -= (z**5-z-1)*(z**4*5-1).inv()
        R.append((bloch(z**-4),bloch((z-1)*z**-6)+18*bloch(z**-1)))
    for a,b in R:
        print("Regulator row",a,b)
    return R[0][0]*R[1][1]-R[0][1]*R[1][0]


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv)>1 else 6000
    scale = int((2*N)**0.4) + 1
    K = 5*scale
    getcontext().prec = 3*scale+35
    pi,gamma = constants(getcontext().prec)
    print('N, K, precision',N,K,getcontext().prec)
    print('Splitting at 2, 3, 19, 151', *(splitting(p) for p in [2,3,19,151]))
    Z = zeta_E(N,K,pi,gamma)
    L = 6*Z/(pi*pi)
    getcontext().prec = scale+8
    det = regulator()
    print('det                ', det)
    print('zeta_E(2)          ',+Z)
    print('L(2,standard)      ',+L)
    print('sqrt(D)L/(pi^4 det)', D(2869).sqrt()*L/(pi**4*det))
