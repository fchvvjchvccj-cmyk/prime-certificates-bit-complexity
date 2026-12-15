"""Jacobi leaf and bridge checks. These use small-modulus periods and integer equations."""
from dataclasses import dataclass
from math import gcd,lcm,isqrt
import json

if __package__:
    from .orbit_race import period,clean
    from .centred_race import search
else:
    from orbit_race import period,clean
    from centred_race import search


def jacobi(d,n):
    if n <= 0 or n%2==0:
        raise ValueError("positive odd denominator required")
    out = 1
    d %= n
    while d:
        while d%2==0:
            d //= 2
            if n%8 in (3,5):
                out = -out
        if n%4==3 and d%4==3:
            out = -out
        d,n = n%d,d
    return out if n==1 else 0


def signed(q):
    return q if q%4==1 else -q


def supports(h,d):
    if h <= 1 or not d:
        return False
    q = abs(d)
    return h%(4*q)==0 or (q%2==1 and h%q==0 and d==signed(q))


def totient(h):
    return sum(gcd(i,h)==1 for i in range(1,h+1))


def check_norm(n,d,w):
    if w is None or n < 2:
        return False
    u,v,k = w
    return (max(abs(u),abs(v)) <= isqrt(n) and abs(k) <= 1+abs(d)
            and gcd(n,v)==1 and u*u-d*v*v == k*n)


def short_pair(n,d,limit=2000):
    # Small controls only. A failed bounded search is inconclusive.
    r = min(limit,isqrt(n))
    if jacobi(d,n)!=1:
        return None
    for v in range(1,r+1):
        if gcd(n,v)!=1:
            continue
        y = (d*v*v)%n
        u = isqrt(y)
        if u*u==y:
            w = u,v,(u*u-d*v*v)//n
            if check_norm(n,d,w):
                return w
    return None


@dataclass(frozen=True)
class Full:
    h: int


@dataclass(frozen=True)
class Half:
    h: int
    d: int
    other: int
    w: tuple


@dataclass(frozen=True)
class Joined:
    left: object
    right: object
    bridge: tuple | None = None


def inspect(n,g):
    if n < 3 or n%2==0:
        raise ValueError("odd input required")
    if isinstance(g,(Full,Half)):
        h = g.h
        if h < 2 or gcd(n,h)!=1:
            raise ValueError("nonunit modulus")
        a = period(n,h)
        m = totient(h)
        if isinstance(g,Full):
            if a!=m:
                raise ValueError("missing character")
        elif not (m==2*a and supports(h,g.d) and jacobi(g.d,n)==1
                  and g.other>0 and g.other%2==1 and gcd(g.other,h)==1
                  and jacobi(g.d,g.other)==-1 and check_norm(n,g.d,g.w)):
            raise ValueError("invalid index-two certificate")
        return h,a
    if not isinstance(g,Joined):
        raise ValueError("unknown node")
    h,a = inspect(n,g.left)
    k,b = inspect(n,g.right)
    common = period(n,gcd(h,k))
    if g.bridge is not None:
        d,e,w = g.bridge
        if not (supports(h,d) and supports(k,e) and jacobi(d,n)==jacobi(e,n)==-1
                and check_norm(n,d*e,w)):
            raise ValueError("invalid parity witness")
        common = lcm(common,2)
    if common%gcd(a,b)!=0:
        raise ValueError("period overlap not covered")
    return lcm(h,k),lcm(a,b)


def verify(n,g):
    try:
        h,_ = inspect(n,g)
        if h*h > n:
            return clean(n,h)
        return search(n,h)[0] is None
    except ValueError:
        return False


def half(n,h,d):
    other = next((i for i in range(1,2*h,2) if gcd(i,h)==1 and jacobi(d,i)==-1),None)
    w = short_pair(n,d)
    if other is None or w is None:
        return None
    return Half(h,d,other,w)


def double(n,h,k):
    d,e = signed(h),signed(k)
    return Joined(Full(h),Full(k),(d,e,short_pair(n,d*e)))


def demos():
    yield 317,Joined(half(317,7,-7),Full(5))
    yield 103,double(103,5,7)
    yield 117,double(117,5,7)
    yield 437,double(437,5,7)


if __name__ == "__main__":
    for n,graph in demos():
        print(n,graph)
        try:
            outcome = inspect(n,graph)
        except ValueError:
            outcome = None
        print(json.dumps(dict(accepted=verify(n,graph),combined=outcome)))
