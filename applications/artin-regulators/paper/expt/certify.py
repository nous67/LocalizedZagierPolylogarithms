"""Exact interval certificate of a nonzero Bloch-Wigner determinant.

Run with Python 3, no third-party modules. Every bound in the certificate is
checked using integers. Decimal strings are converted exactly to fractions.
This checks the regulator and cycle identities only. It does not evaluate L.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Please enable assertions for verification.")

# Arithmetic modulo X^5-X-1. Check all complements and inverse identities.
def mul(*factors):
    x = (1,0,0,0,0)
    for y in factors:
        h = [0]*9
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                h[i+j] += a*b
        for i in range(8,4,-1):
            h[i-4] += h[i]
            h[i-5] += h[i]
        x = tuple(h[:5])
    return x

def check_identities():
    e = mul()
    a, b = (0,1,0,0,0), (-1,1,0,0,0)
    ai, bi = (-1,0,0,0,1), (0,1,1,1,1)
    assert mul(a,ai) == mul(b,bi) == e
    def power(j):
        return mul(*([ai]*j))
    for x,y in [(power(4),power(5)),
                (mul(b,power(6)),mul(bi,power(12))),
                (ai,mul(b,ai))]:
        assert tuple(i+j for i,j in zip(x,y)) == e
    # For [a^u b^v] with complement a^w b^x, the boundary coefficient
    # with the convention z wedge (1-z) is u*x-v*w.
    assert (-4)*0-0*(-5) == 0
    assert ((-6)*(-1)-1*(-12))+18*((-1)*1-0*(-1)) == 0


# Closed intervals with endpoints in 10^(-80) Z. All operations round outwards.
S = 10**80
def ceil(n,d):
    return -((-n)//d)

class I:
    def __init__(self,l,h):
        assert l <= h
        self.l,self.h = l,h
    def __neg__(self):
        return I(-self.h,-self.l)
    def __add__(self,b):
        return I(self.l+b.l,self.h+b.h)
    def __sub__(self,b):
        return self+(-b)
    def __mul__(self,b):
        if isinstance(b,int):
            return I(min(b*self.l,b*self.h),max(b*self.l,b*self.h))
        p = [x*y for x in (self.l,self.h) for y in (b.l,b.h)]
        return I(min(p)//S,ceil(max(p),S))
    def __truediv__(self,b):
        if isinstance(b,int):
            assert b>0
            return I(self.l//b,ceil(self.h,b))
        assert b.l>0
        return self*I(S*S//b.h,ceil(S*S,b.l))
    def inside(self,l,h):
        return l*S < self.l <= self.h < h*S
    def report(self,digits=12):
        t = 10**digits
        a,b = self.l*t//S,ceil(self.h*t,S)
        def fmt(v):
            return ('-' if v<0 else '')+str(abs(v)//t)+'.'+str(abs(v)%t).zfill(digits)
        return '['+fmt(a)+', '+fmt(b)+']'


def point(x):
    z = S*Q(x)
    assert z.denominator == 1
    return I(z.numerator,z.numerator)


class C:
    def __init__(self,x,y):
        self.x,self.y = x,y
    def __neg__(self):
        return C(-self.x,-self.y)
    def __add__(self,b):
        return C(self.x+b.x,self.y+b.y)
    def __sub__(self,b):
        return self+(-b)
    def __mul__(self,b):
        if isinstance(b,int):
            return C(self.x*b,self.y*b)
        return C(self.x*b.x-self.y*b.y, self.x*b.y+self.y*b.x)
    def sq(self):
        return self.x*self.x+self.y*self.y
    def inv(self):
        s = self.sq()
        return C(self.x/s,-self.y/s)
    def __pow__(self,k):
        if k<0:
            return self.inv()**(-k)
        return self*(self**(k-1)) if k else ONE

ONE = C(point(1),point(0))


def enclose_root(x,y):
    c = C(point(x),point(y))
    r = Q(1,10**48)
    assert c.sq().h<4*S
    assert (c**4*5-ONE).sq().l>S
    # Rescale f(c) by 1/r before squaring to avoid loss of precision.
    assert ((c**5-c-ONE)*(10**48)).sq().h*4<S
    # On |w|=r the Taylor terms with degree >=2 are bounded by
    # (10*2^3 + 10*2^2 + 5*2 + 1)r^2. Rouche against f'(c) w.
    assert 131*r*r<r/2
    err = I(-S//10**48,S//10**48)
    z = c+C(err,err)
    assert z.y.l>0
    return z


def bloch(z):
    """Evaluate D(z) with D(1/z)=D(1-z)=-D(z) used by the caller."""
    # Li2(z) and log(1-z) are evaluated in |z| < q, and
    # log |z| = atanh(t), t=(|z|^2-1)/(|z|^2+1).
    q = Q(23,25)
    assert z.sq().h < S*q*q
    t = (z.sq()-point(1))/(z.sq()+point(1))
    b = Q(15,16)
    assert t.inside(-b,b)
    N = 440
    power = ONE
    imag2, arg = point(0),point(0)
    for k in range(1,N+1):
        power = power*z
        imag2 += power.y/(k*k)
        arg -= power.y/k
    def error(s,k,d):
        bound = s**k/(1-s)/k**d
        n = ceil(S*bound.numerator,bound.denominator)
        return I(-n,n)
    imag2 += error(q,N+1,2)
    arg += error(q,N+1,1)
    logabs = point(0)
    w = t
    for k in range(N):
        logabs += w/(2*k+1)
        w = w*(t*t)
    logabs += error(b,2*N+1,1)
    return imag2+logabs*arg


if __name__ == '__main__':
    check_identities()
    p = enclose_root('0.18123244446987538390180023778112063996871646618462',
                     '1.08395410131771066843034449298076657427364024315512')
    m = enclose_root('-0.76488443360058472602982318770854173032899665194737',
                     '0.35247154603172624931794709140258105439420648082425')
    assert p.x.l>0>m.x.h
    a = -bloch(ONE-p**(-4))
    b = -bloch(ONE-(p-ONE)*p**(-6))+bloch(p**(-1))*18
    c = -bloch(m**4)
    d = -bloch(((m-ONE)*m**(-6)).inv())-bloch(m)*18
    det = a*d-b*c
    print('Exact unit and boundary identities verified.')
    print(a.report(), b.report())
    print(c.report(), d.report())
    print('determinant', det.report())
    assert det.inside(Q('8.289591913'),Q('8.289591915'))
