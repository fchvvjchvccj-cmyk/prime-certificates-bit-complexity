"""Small cyclotomic orbit certificates, using integer arithmetic only."""
from dataclasses import dataclass
from math import gcd, lcm, isqrt
import json

if __package__:
    from .norm_race import trim,cyclo
else:
    from norm_race import trim,cyclo


def orbit(n,h):
    if h < 1 or gcd(n,h) != 1:
        raise ValueError("nonunit base or bad modulus")
    one = 1%h
    x = one
    a = n%h
    while True:
        yield x
        x = x*a%h
        if x == one:
            break


def period(n,h):
    return sum(1 for _ in orbit(n,h))


def rem(n,g,f):
    """Monic division in (Z/nZ)[X], including composite inputs."""
    if not f or f[-1] != 1:
        raise ValueError("monic divisor required")
    g = trim([x%n for x in g])
    while len(g) >= len(f):
        j,c = len(g)-len(f),g[-1]
        for i,x in enumerate(f):
            g[i+j] = (g[i+j]-x*c)%n
        trim(g)
    return g


def rotate(n,h,f):
    out = [0]*h
    for i,c in enumerate(f):
        j = (n%h)*i%h
        out[j] = (out[j]+c)%n
    return trim(out)


def local(n,h,f):
    if n < 2 or h < 2 or gcd(n,h) != 1:
        return False
    d = period(n,h)
    if f is None:
        return d == len(cyclo(h))-1
    if len(f) != d+1 or f[-1] != 1 or any(c<0 or c>=n for c in f):
        return False
    return not rem(n,cyclo(h),f) and not rem(n,rotate(n,h,f),f)


def monic_gcd(n,g,f):
    """Search only. A nonunit pivot means that this trial was inconclusive."""
    g,f = trim([z%n for z in g]),trim([z%n for z in f])
    while f:
        if gcd(n,f[-1]) != 1:
            return None
        s = pow(f[-1],-1,n)
        f = [z*s%n for z in f]
        g,f = f,rem(n,g,f)
    return tuple(g)


@dataclass(frozen=True)
class Leaf:
    h: int
    f: tuple | None = None


@dataclass(frozen=True)
class Join:
    left: object
    right: object
    links: tuple = ()


def find(n,h,limit=5000):
    """Probe short shifts of the orbit sum; no factorization of n-1."""
    if h < 2 or n < 2 or gcd(n,h) != 1:
        return None
    if local(n,h,None):
        return Leaf(h)
    sums = [0]*h
    for i in orbit(n,h):
        sums[i] = 1
    for c in range(min(limit,n)):
        sums[0] = -c
        f = monic_gcd(n,cyclo(h),sums)
        if f and local(n,h,f):
            return Leaf(h,f)
    return None


def combined(n,plan,check_local=local):
    """Return the checked modulus and period, without scanning its orbit."""
    if isinstance(plan,Leaf):
        if not check_local(n,plan.h,plan.f):
            raise ValueError("invalid leaf")
        return plan.h,period(n,plan.h)
    if not isinstance(plan,Join):
        raise ValueError("invalid plan")
    h,d = combined(n,plan.left,check_local)
    k,e = combined(n,plan.right,check_local)
    aligned = period(n,gcd(h,k))
    for u,v,tag in plan.links:
        if not (u>0 and v>0 and h%u==0 and k%v==0 and isinstance(tag,Leaf)
                and tag.h==lcm(u,v) and check_local(n,tag.h,tag.f)):
            raise ValueError("invalid cross test")
        aligned = lcm(aligned,gcd(period(n,u),period(n,v)))
    if aligned%gcd(d,e):
        raise ValueError("missing exponent alignment")
    return lcm(h,k),lcm(d,e)


def clean(n,h):
    if n < 2 or h <= isqrt(n):
        return False
    return all(y<=1 or y*y>n or n%y for y in orbit(n,h))


def verify(n,plan):
    try:
        h,_ = combined(n,plan)
        return clean(n,h)
    except ValueError:
        return False


def demos():
    yield 317,Join(find(317,7),find(317,5))
    yield 1019,Join(find(1019,12),find(1019,20))
    yield 1019,Join(find(1019,15),find(1019,4),((3,4,find(1019,12)),))
    # Both leaves are valid but their exponents are not aligned.
    yield 899,Join(find(899,15),find(899,4))


if __name__ == "__main__":
    for n,plan in demos():
        print(n,plan)
        print(json.dumps(dict(accepted=verify(n,plan),
                              combined=combined(n,plan) if verify(n,plan) else None)))
