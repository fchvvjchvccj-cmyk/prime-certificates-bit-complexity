"""Cyclic annihilators for BitRace.ShiftRace. Only exact integer arithmetic.

All powers in selector checks have exponents or moduli controlled by h.
The cost of producing the coefficients and the global scan are separate.
"""
from dataclasses import dataclass
from math import gcd

from .orbit_race import orbit, clean, find
from .character_race import totient


@dataclass(frozen=True)
class Packet:
    h: int
    shifts: tuple
    coeffs: tuple


def prime_divisors(m):
    k = 2
    while k*k <= m:
        if m % k == 0:
            yield k
            while m % k == 0:
                m //= k
        k += 1
    if m > 1:
        yield m


def cyclic(n, h, g):
    """A generator certificate for the auxiliary unit group only."""
    if h <= 1 or gcd(n,h) != 1 or gcd(g,h) != 1:
        raise ValueError("bad moduli or nonunit")
    phi = totient(h)
    if any(pow(g, phi//q, h) == 1 for q in prime_divisors(phi)):
        raise ValueError("not a generator")
    m = phi // sum(1 for _ in orbit(n,h))
    return tuple(pow(g,m//q,h) for q in prime_divisors(m))


def cover(n, h, shifts):
    """Test inclusion by actual powers, with an accelerated sufficient path for 2-groups."""
    if h <= 1 or gcd(n,h) != 1 or any(a < 1 or a >= h or gcd(a,h) != 1 for a in shifts):
        return False
    H = set(orbit(n,h))
    target = {a*y % h for a in shifts for y in H}
    if target & H:
        return False
    m = totient(h)//len(H)
    double = m & (m-1) == 0
    for x in range(1,h):
        if x in H or gcd(x,h) != 1:
            continue
        y = x
        # y is always a power of x. Reaching the identity coset can
        # only be used to stop early on the double path for a 2-group.
        while y not in target:
            if y in H:
                return False
            y = y*(y if double else x) % h
    return True


def perm(h, a, coeffs):
    y = [0]*h
    for i,c in enumerate(coeffs):
        y[a*i % h] += c
    return tuple(y)


def convolution(n, x, y):
    """Kronecker packing with no carry, then reduce modulo X^h - 1 and n."""
    h = len(x)
    if (n < 2 or h == 0 or h != len(y) or any(not 0 <= v < n for v in x)
            or any(not 0 <= v < n for v in y)):
        raise ValueError("expected nonempty equal length tables in [0,n)")
    width = ((h*(n-1)**2).bit_length()+7)//8
    def pack(z):
        return int.from_bytes(b"".join(v.to_bytes(width,"little") for v in z),"little")
    raw = (pack(x)*pack(y)).to_bytes(2*h*width,"little")
    def slot(i):
        return int.from_bytes(raw[i*width:(i+1)*width],"little")
    return tuple((slot(j)+slot(j+h)) % n for j in range(h))


def local(n, packet):
    h, A, f = packet.h, packet.shifts, packet.coeffs
    if (n < 2 or h <= 1 or gcd(n,h) != 1 or len(f) != h or
            any(v < 0 or v >= n for v in f) or not any(gcd(v,n) == 1 for v in f)):
        return False
    if perm(h,n%h,f) != f or not cover(n,h,A):
        return False
    for a in A:
        g = perm(h,a,f)
        if sum(f[i]*g[-i] for i in range(h)) % n:
            return False
        if any(convolution(n,f,g)):
            return False
    return True


def verify(n, packet):
    return local(n,packet) and clean(n,packet.h)


def linear(n, h, r, A):
    """Trial vector from a short geometric sequence. Do not trust it until checked."""
    x = 1
    table = []
    for _ in range(h):
        table.append(x)
        x = x*r % n
    return Packet(h,tuple(A),tuple(table))


def from_factor(n, h, P, A):
    """Lift an earlier monic factor by X P'(X) ((X^h-1)/P), reduced cyclically."""
    if h <= 1 or n < 2 or len(P) < 2 or len(P)>h+1 or P[-1] != 1:
        raise ValueError("expected monic factor")
    d = len(P)-1
    v = [-1]+[0]*(h-1)+[1]
    out = [0]*h
    for j in range(h-d,-1,-1):
        c = v[j+d]
        for i,p in enumerate(P):
            v[i+j] = (v[i+j] - p*c) % n
            out[(i+j)%h] = (out[(i+j)%h] + i*p*c) % n
    if any(v):
        raise ValueError("inexact factor")
    return Packet(h,tuple(A),tuple(out))


def trial(n,h,g):
    A = cyclic(n,h,g)
    if not A:
        return Packet(h,A,(1,)+(0,)*(h-1))
    leaf = find(n,h,limit=min(n,2000))
    if leaf is None:
        return None
    return from_factor(n,h,leaf.f,A)


def demos():
    for n,h,g,k in [(103,17,3,8),(389,97,5,5),(1543,257,3,7),(917519,65537,3,5)]:
        yield n,linear(n,h,k,cyclic(n,h,g))
    for n,h,g in [(317,7,3),(43,13,2),(11,31,3),(101,13,2)]:
        yield n,trial(n,h,g)


if __name__ == "__main__":
    for n,p in demos():
        if p is not None:
            d = len(list(orbit(n,p.h)))
            print(n,p.h,d,totient(p.h)//d,p.shifts,local(n,p),verify(n,p))
