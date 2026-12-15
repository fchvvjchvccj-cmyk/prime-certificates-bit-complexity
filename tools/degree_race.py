"""Early stop on verified partial cyclotomic splits, never on an assumed prime input."""
from dataclasses import dataclass
from math import gcd, isqrt

from .orbit_race import clean, orbit, period, monic_gcd
from .norm_race import cyclo
from .accumulate_race import charge


def prime(h):
    """Small auxiliary-modulus guard; its cost is not part of a product clock."""
    return h>=2 and all(h%i for i in range(2,isqrt(h)+1))


def middle(m):
    if m<2:
        raise ValueError("index must be at least two")
    if m==2:
        return 1
    return m//2-(0 if m%2 else (1 if m%4==0 else 2))


@dataclass(frozen=True)
class Piece:
    left: tuple
    right: tuple


def quotient(n,f,p):
    """Exact division by a monic polynomial, valid over a ring with zero divisors."""
    if n<=1 or not p or p[-1]!=1 or len(f)<len(p):
        return None
    t = [x%n for x in f]
    q = [0]*(len(f)-len(p)+1)
    for j in range(len(q)-1,-1,-1):
        c = t[j+len(p)-1]
        q[j] = c
        for i,a in enumerate(p):
            t[i+j] = (t[i+j]-a*c)%n
    return None if any(t) else tuple(q)


def product(n,h,f):
    if n<=1 or h<=1 or len(f.left)+len(f.right)!=h+1:
        return False
    if any(not g or g[-1]!=1 or any(not 0<=x<n for x in g) for g in (f.left,f.right)):
        return False
    t = [0]*h
    for i,a in enumerate(f.left):
        for j,b in enumerate(f.right):
            t[i+j] += a*b
    return all(x%n==1 for x in t)


def local(n,h,pieces):
    if n<=1 or not prime(h) or gcd(n,h)!=1:
        return False
    g = h-1
    for f in pieces:
        if not product(n,h,f):
            return False
        g = gcd(g,len(f.left)-1)
    return period(n,h)%g==0


def verify(n,h,pieces):
    return local(n,h,pieces) and clean(n,h)


def zero_test(n,h,probe):
    if n<=1 or not prime(h) or gcd(n,h)!=1:
        return None
    p = monic_gcd(n,cyclo(h),probe)
    if p is None or len(p)<2 or len(p)>=h:
        return None
    q = quotient(n,cyclo(h),p)
    if q is None:
        return None
    f = Piece(p,q)
    return f if product(n,h,f) else None


def probes(n,h,radius):
    """Orbit sums and short sums of two cosets. Exponents are auxiliary only."""
    seen = set()
    H = tuple(orbit(n,h))
    groups = []
    for i in range(1,h):
        if i in seen:
            continue
        row = tuple(i*k%h for k in H)
        groups.append(row)
        seen.update(row)
    for row in ((),*groups[1:]):
        a = [0]*h
        for k in H+row:
            a[k] = 1
        for t in range(-radius,radius+1):
            a[0] = t
            yield tuple(a)


def search(n,h,radius=5):
    """Stop immediately on sufficient degree gcd. Dropped probes count as failures."""
    if n<=1 or not prime(h) or gcd(n,h)!=1 or radius<0:
        return None
    d = period(n,h)
    g = h-1
    if g==d:
        return ()
    out = []
    for u in probes(n,h,radius):
        f = zero_test(n,h,u)
        if f is None:
            continue
        v = gcd(g,len(f.left)-1)
        if v<g:
            g = v
            out.append(f)
            if d%g==0:
                return tuple(out)
    return None


def price(k,h,b):
    if not prime(h) or k<=0 or b<2:
        raise ValueError("bad product geometry")
    w = k*((2*b+h.bit_length()+1+k-1)//k)
    return w,charge(k,h*(w//k))


def demos():
    yield 37,19,zero_test(37,19,(3,1,1)+(0,)*14+(1,1))
    yield 47,23,zero_test(47,23,(-3,1)+(0,)*15+(1,))
    yield 5,31,zero_test(5,31,(-1,1,0,0,0,1)+(0,)*19+(1,))


def pair():
    a = Piece((1,49,85,49,1),(1,55,2,20,69,20,2,55,1))
    b = Piece((1,96,20,76,20,96,1),(1,8,37,24,37,8,1))
    return a,b


if __name__ == "__main__":
    for n,h,f in demos():
        print(n,h,period(n,h),len(f.left)-1,verify(n,h,[f]))
    print("pair", [local(103,13,[f]) for f in pair()],verify(103,13,pair()))
    for h in (5,7,11,13,17):
        print(h,price(16384,h,131072))
