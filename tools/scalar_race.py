"""A single evaluation point and one scalar per nontrivial auxiliary test."""
from functools import lru_cache
from math import comb, gcd
import json

if __package__:
    from .norm_race import cyclo
    from .orbit_race import Leaf, Join, orbit, combined, clean, local
else:
    from norm_race import cyclo
    from orbit_race import Leaf, Join, orbit, combined, clean, local


def probe(n,h,t):
    """Product of t-X^i modulo n and X^h-1, updated by shifts."""
    row = [1]+[0]*(h-1)
    t %= n
    for i in orbit(n,h):
        row = [(t*a-row[(j-i)%h])%n for j,a in enumerate(row)]
    return tuple(row)


@lru_cache(maxsize=2048)
def trace_power(h,i):
    """Sum of X^i over primitive h-th roots, over the integers."""
    return (h if i%h == 0 else 0)-sum(trace_power(d,i%d) for d in range(1,h) if h%d==0)


def characteristic(h,w):
    """Use integer power sums and exact Newton divisions for small h."""
    m = len(cyclo(h))-1
    if len(w) != h:
        raise ValueError("expected h slots")
    tau = [trace_power(h,i) for i in range(h)]
    row = [1]+[0]*(h-1)
    traces = []
    poly = [1]
    nz = [(j,v) for j,v in enumerate(w) if v]
    for k in range(1,m+1):
        row = [sum(v*row[(i-j)%h] for j,v in nz) for i in range(h)]
        traces.append(sum(x*y for x,y in zip(row,tau)))
        z,rem = divmod(-sum(poly[j]*traces[k-1-j] for j in range(k)),k)
        if rem:
            raise ArithmeticError("inexact Newton division")
        poly.append(z)
    return tuple(reversed(poly))


def eval_mod(poly,t,n):
    z = 0
    for a in reversed(poly):
        z = (z*t+a)%n
    return z


def pair(n,h,t):
    d = sum(1 for _ in orbit(n,h))
    poly = tuple(c%n for c in characteristic(h,probe(n,h,t)))
    shift = tuple((comb(i,d)*poly[i])%n for i in range(d,len(poly)))
    return poly,shift


def passes(n,h,t,c):
    if c is None:
        return local(n,h,None)
    if n < 2 or h < 2 or gcd(n,h) != 1 or not 0 <= c < n:
        return False
    f,g = pair(n,h,t)
    return eval_mod(f,c,n)==0 and gcd(eval_mod(g,c,n),n)==1


def scalars(n,h,t,limit=20000):
    """Finite control only. A failed search is inconclusive."""
    f,g = pair(n,h,t)
    return [c for c in range(min(n,limit))
            if eval_mod(f,c,n)==0 and gcd(eval_mod(g,c,n),n)==1]


def find(n,h,t,limit=20000):
    if local(n,h,None):
        return Leaf(h)
    w = scalars(n,h,t,limit)
    return Leaf(h,w[0]) if w else None


def verify(n,t,plan):
    try:
        h,_ = combined(n,plan,lambda n,h,c: passes(n,h,t,c))
        return clean(n,h)
    except ValueError:
        return False


def marker(z,bits):
    if not 0 <= z < (1 << bits):
        raise ValueError("bad raw word")
    return (1 << (bits+3))+8*z+3


def budget(bits):
    if bits < 131072:
        raise ValueError("outside the proved sampling range")
    s = bits.bit_length()
    u = max(32,s+4)
    return dict(bits=bits,seed=1+s*(s+1),max_h_exp=2*u,bad_exponent=8*u,
                loss_power=1+s*(s+1)-(8*u+1))


if __name__ == "__main__":
    for n,h,k in ((317,7,5),(1019,12,20),(899,15,4)):
        t = marker(0,1)
        plan = Join(find(n,h,t),find(n,k,t))
        print(n,t,plan,verify(n,t,plan))
    print(json.dumps(budget(131072)))
