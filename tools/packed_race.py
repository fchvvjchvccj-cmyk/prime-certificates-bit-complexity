"""Packed shift checking without Fourier scalars. Exact arithmetic and component times."""
from dataclasses import dataclass
from math import gcd
from .shift_race import cover,perm
from .half_race import demos


def width(h,b):
    if h<=0 or b<0:
        raise ValueError("invalid width parameters")
    return 2*b+3*h.bit_length()+3


def product_steps(k,h,w):
    """Cost of MulDigit.check_product on rows ALREADY in place, including stop."""
    if min(k,h,w)<1:
        raise ValueError("nonpositive bound")
    cols = (2*w*h+k-1)//k
    return cols,(16*k+8)*cols**2+4*cols+1


def pack(v,w):
    z = 0
    for c in reversed(v):
        if c<0 or c>=1<<w:
            raise ValueError("bad digit")
        z = (z<<w)+c
    return z


def folded(x,y,w):
    """Reject widths for which even one slot could equal B-1."""
    h = len(x)
    if h!=len(y) or not h or w<1 or h*max(max(x),max(y))**2+1>=1<<w:
        raise ValueError("insufficient or empty slots")
    z = (pack(x,w)*pack(y,w))%((1<<(h*w))-1)
    mask = (1<<w)-1
    return tuple((z>>(w*i))&mask for i in range(h))


@dataclass(frozen=True)
class Input:
    u: int
    w: int
    shifts: tuple
    x: tuple


def make(plan,word):
    if len(word)!=len(plan.classes) or any(abs(a)>=plan.bound for a in word):
        raise ValueError("invalid compressed word")
    h = plan.h
    b = (plan.bound-1).bit_length()
    u = h*(1<<b)
    s = [0]*h
    for c,row in zip(word,plan.classes):
        for i in row:
            s[i] = c
    s[0] = -sum(s)
    return Input(u,width(h,b),plan.shifts,tuple(a+u for a in s))


def inspect(n,p):
    """Local test only. End-of-graph small-divisor checks are still required."""
    x,u,w,A = p.x,p.u,p.w,p.shifts
    h = len(x)
    if n<=1 or h<=1 or gcd(n,h)!=1 or u<0 or w<=0 or any(v<0 or v>2*u for v in x):
        return False
    if sum(x)!=h*u or h*(2*u)**2+1>=1<<w:
        return False
    f = tuple((c-u)%n for c in x)
    if not any(gcd(v,n)==1 for v in f) or perm(h,n%h,f)!=f or not cover(n,h,A):
        return False
    target = h*u**2 % n
    for a in A:
        y = perm(h,a,x)
        if any(r%n!=target for r in folded(x,y,w)):
            return False
    return True


if __name__ == "__main__":
    for n,p,c in demos():
        data = make(p,c)
        print(n,p.h,data.u,data.w,inspect(n,data))
    # No giant arithmetic required to compare row counts.
    for h in (5,7,11,13,17,19,257,65537):
        w = width(h,65536)
        layers,bill = product_steps(16384,h,w)
        print(h,w,layers,bill,11453802336-(158328378+bill))
