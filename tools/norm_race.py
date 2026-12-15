"""Small power-free local searches. The checker uses integer determinants."""
import json
from functools import lru_cache
from math import gcd, isqrt, lcm
from random import Random

if __package__:
    from .lifting_race import global_test
else:
    from lifting_race import global_test


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(a,b):
    if not b or b[-1] != 1:
        raise ValueError("nonmonic divisor")
    a = trim(list(a))
    q = [0]*max(0,len(a)-len(b)+1)
    while len(a) >= len(b):
        j,c = len(a)-len(b),a[-1]
        q[j] = c
        for i,v in enumerate(b):
            a[i+j] -= c*v
        trim(a)
    return tuple(q),tuple(a)


@lru_cache(maxsize=128)
def cyclo(h):
    if h < 1:
        raise ValueError("invalid order")
    f = (-1,)+(0,)*(h-1)+(1,)
    for d in range(1,h):
        if h%d == 0:
            f,r = divide(f,cyclo(d))
            if r:
                raise ArithmeticError("inexact cyclotomic division")
    return f


def determinant(a):
    """Fraction-free Bareiss elimination over Z."""
    m = [list(r) for r in a]
    sign,last = 1,1
    for i in range(len(m)-1):
        p = next((k for k in range(i,len(m)) if m[k][i]),None)
        if p is None:
            return 0
        if p != i:
            m[i],m[p] = m[p],m[i]
            sign *= -1
        pivot = m[i][i]
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                numerator = pivot*m[j][k]-m[j][i]*m[i][k]
                m[j][k],rem = divmod(numerator,last)
                if rem:
                    raise ArithmeticError("inexact integer pivot")
        last = pivot
    return sign*m[-1][-1] if m else 1


def coefficients(h,poly):
    """Constant and linear coefficients of Res(Phi_h(T),Y-poly(T))."""
    g = cyclo(h)
    d = len(g)-1
    cols = []
    r = divide(poly,g)[1]
    for _ in range(d):
        cols.append([-x for x in r]+[0]*(d-len(r)))
        r = divide((0,)+r,g)[1]
    det = determinant(cols)
    trace = 0
    for j in range(d):
        trace += determinant([row[:j]+row[j+1:] for i,row in enumerate(cols) if i != j])
    return det,trace


def check(n,h,poly):
    if n < 2 or h < 1 or gcd(n,h) != 1:
        return False
    det,slope = coefficients(h,poly)
    return det%n == 0 and gcd(slope,n) == 1


def verify(n,family):
    if not family or not all(check(n,h,v) for h,v in family.items()):
        return False
    try:
        return global_test(n,lcm(*family))[0] is None
    except ValueError:
        return False


def possible(n,h,poly):
    """Optional rejection filter only. A nonunit pivot skips this trial."""
    f,g = [x%n for x in cyclo(h)],trim([x%n for x in poly])
    while g:
        if gcd(g[-1],n) != 1:
            return False
        a = pow(g[-1],-1,n)
        g = [(x*a)%n for x in g]
        while len(f) >= len(g):
            c,j = f[-1],len(f)-len(g)
            for i,b in enumerate(g):
                f[i+j] = (f[i+j]-c*b)%n
            trim(f)
        f,g = g,f
    return len(f) == 2


def find(n,h,radius,seed=1,trials=30000):
    rng = Random(seed)
    dim = len(cyclo(h))-1
    for k in range(1,trials+1):
        f = tuple(rng.randint(-radius,radius) for _ in range(dim))
        if possible(n,h,f) and check(n,h,f):
            return f,k
    return None,trials


def fraction(n,h):
    r = isqrt(n)
    for a in range(1,r+1):
        for b in range(-r,r+1):
            if gcd(a,b) == 1 and possible(n,h,(b,a)) and check(n,h,(b,a)):
                return b,a
    return None


if __name__ == "__main__":
    for p,h,r in [(1009,21,1),(12289,32,1),(40961,40,1),(65537,128,1),(1649,16,4)]:
        f,k = find(p,h,r)
        print(json.dumps([p,h,k,f,f and coefficients(h,f),f and verify(p,{h:f})]))
