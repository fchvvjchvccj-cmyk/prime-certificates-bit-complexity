"""Orbit resolvent reconstruction from shifted rows and Newton sums."""
from functools import lru_cache
from math import gcd
import json

if __package__:
    from .orbit_race import Join, Leaf, orbit, local, clean, combined
    from .norm_race import cyclo
    from .scalar_race import eval_mod, marker
else:
    from orbit_race import Join, Leaf, orbit, local, clean, combined
    from norm_race import cyclo
    from scalar_race import eval_mod, marker


class Nonunit(ValueError):
    """A diagonal pivot cannot be inverted."""


@lru_cache(maxsize=128)
def traces(h):
    """Trace of 1,X,...,X^(h-1) in the h-th cyclotomic algebra."""
    f = cyclo(h)[::-1]
    m = len(f)-1
    out = [m]
    for i in range(1,h):
        # The cyclotomic polynomial has no coefficients beyond m.
        s = i*f[i] if i<=m else 0
        out.append(-s-sum(f[k]*out[i-k] for k in range(1,min(m,i-1)+1)))
    return tuple(out)


def sweep(row,exponents,t,modulus=None):
    for e in exponents:
        row = [t*x-row[i-e] for i,x in enumerate(row)]
        if modulus is not None:
            row = [a%modulus for a in row]
    return row


def reconstruct(n,h,t,exact=False):
    """Compute Q in ascending coefficient order, or Q modulo n."""
    if n < 2 or h < 2 or gcd(n,h) != 1:
        raise ValueError("invalid input or auxiliary modulus")
    exponents = list(orbit(n,h))
    d = len(exponents)
    tau = traces(h)
    m,r = divmod(tau[0],d)
    if r or m == 0:
        raise ArithmeticError("incorrect degree")
    row = [1]+[0]*(h-1)
    out = [1]
    sums = []
    if not exact:
        t %= n
    for k in range(1,m+1):
        pivot = k*d
        if not exact and gcd(pivot,n) != 1:
            raise Nonunit("unusable pivot")
        row = sweep(row,exponents,t,None if exact else n)
        moment = sum(a*b for a,b in zip(row,tau))
        sums.append(moment if exact else moment%n)
        numerator = -sum(out[i]*sums[k-1-i] for i in range(k))
        if exact:
            a,r = divmod(numerator,pivot)
            if r:
                raise ArithmeticError("non-integral Newton step")
        else:
            a = numerator*pow(pivot,-1,n)%n
        out.append(a)
    return tuple(reversed(out))


def simple(n,f,c):
    if not 0 <= c < n or eval_mod(f,c,n):
        return False
    deriv = tuple(i*f[i] for i in range(1,len(f)))
    return gcd(n,eval_mod(deriv,c,n)) == 1


def passes(n,h,t,c):
    if c is None:
        return local(n,h,None)
    try:
        f = reconstruct(n,h,t)
    except ValueError:
        return False
    return simple(n,f,c)


def choices(n,h,t,limit=20000):
    """Small integer examples only. Missing a root is inconclusive."""
    f = reconstruct(n,h,t)
    if len(f)==2:
        c = (-f[0])%n
        return [c] if simple(n,f,c) else []
    return [c for c in range(min(n,limit)) if simple(n,f,c)]


def find(n,h,t):
    if local(n,h,None):
        return Leaf(h)
    c = choices(n,h,t)
    return Leaf(h,c[0]) if c else None


def verify(n,t,plan):
    try:
        h,_ = combined(n,plan,lambda n,h,c: passes(n,h,t,c))
        return clean(n,h)
    except ValueError:
        return False


def scaled(n,k,z,bits):
    if n<=1 or n%2==0 or k<1:
        raise ValueError("an odd input and positive block are required")
    x = marker(z,bits)
    limbs = (n.bit_length()+k+1)//k
    return x*pow(1 << (k*limbs),-1,n)%n


if __name__ == "__main__":
    for n,h,t in ((317,7,19),(1019,12,19),(1019,15,19),(1019,20,19),
                  (1019,12,0),(899,15,19)):
        d = len(list(orbit(n,h)))
        f = reconstruct(n,h,t)
        print(json.dumps(dict(n=n,h=h,t=t,d=d,degree=len(f)-1,
                              slots=h*d*(len(f)-1),coefficients=f,roots=choices(n,h,t))))
