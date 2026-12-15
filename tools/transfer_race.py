"""Reuse one scalar root for other points and divisor moduli."""
from dataclasses import dataclass
from math import gcd
import json

if __package__:
    from .orbit_race import orbit
    from .resolvent_race import reconstruct,simple,traces,sweep
    from .scalar_race import eval_mod,probe
else:
    from orbit_race import orbit
    from resolvent_race import reconstruct,simple,traces,sweep
    from scalar_race import eval_mod,probe


def divide_at(n,q,c):
    carry = 0
    out = []
    for val in reversed(q[1:]):
        carry = (c*carry+val)%n
        out.append(carry)
    return tuple(reversed(out))


@dataclass(frozen=True)
class Source:
    n: int
    h: int
    t: int
    c: int
    weights: tuple
    cache: tuple

    def request(self,v,a,s):
        if not (v>1 and self.h%v==0 and gcd(a,v)==1):
            raise ValueError("target must divide h and the exponent must be a unit")
        row = probe(self.n,v,s)
        stride = (self.h//v)*a
        return sum(x*self.cache[(i*stride)%self.h] for i,x in enumerate(row))%self.n

    def checked(self,v,a,s):
        y = self.request(v,a,s)
        if not simple(self.n,reconstruct(self.n,v,s),y):
            return None
        return y

    def all_checked(self,v,s):
        # Each coset of powers of n needs only one representative.
        if v < 2 or self.h%v:
            raise ValueError("not a divisor request")
        g = reconstruct(self.n,v,s)
        used = set()
        labels = set()
        for a in range(1,v):
            if a in used or gcd(a,v)!=1:
                continue
            used.update((a*y)%v for y in orbit(self.n,v))
            y = self.request(v,a,s)
            if simple(self.n,g,y):
                labels.add(y)
        return sorted(labels)


def prepare(n,h,t,c):
    if not 1 < h < n:
        raise ValueError("source order outside the verified range")
    q = reconstruct(n,h,t)
    if not simple(n,q,c):
        raise ValueError("invalid source root")
    exponents = tuple(orbit(n,h))
    H = divide_at(n,q,c)
    den = len(exponents)*eval_mod(H,c,n)%n
    if gcd(den,n) != 1:
        raise ValueError("nonunit derivative or period")
    inv = pow(den,-1,n)
    A = [0]*h
    for coeff in reversed(H):
        A = sweep(A,exponents,t%n,n)
        A[0] = (A[0]+coeff)%n
    tau = traces(h)
    weights = tuple((x*inv)%n for x in A)
    cache = tuple(sum(w*tau[(i+j)%h] for i,w in enumerate(weights))%n
                  for j in range(h))
    return Source(n,h,t,c,weights,cache)


if __name__ == "__main__":
    origin = prepare(1019,20,19,187)
    for v in (20,10,5,4,2):
        for s in (0,19,27,607):
            print(json.dumps(dict(v=v,s=s,first=origin.request(v,1,s),
                                  checked=origin.all_checked(v,s))))
