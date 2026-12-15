"""Small exact experiments for BitRace.HalfRace. No external field oracle is trusted."""
from dataclasses import dataclass
from itertools import product, islice
from math import gcd, isqrt

from .orbit_race import orbit, find, rem, local as check_factor
from .shift_race import Packet, prime_divisors, cyclic, local, verify


@dataclass(frozen=True)
class Layout:
    h: int
    classes: tuple
    shifts: tuple
    jumps: tuple
    gap: int
    bound: int

    def packet(self, n, word):
        if len(word) != len(self.classes) or any(abs(x) >= self.bound for x in word):
            raise ValueError("word does not fit")
        f = [0]*self.h
        for c, row in zip(word,self.classes):
            for i in row:
                f[i] = c % n
        f[0] = -sum(f) % n
        return Packet(self.h,self.shifts,tuple(f))


def layout(n,h,g):
    if n < 4 or h < 2 or any(h%k==0 for k in range(2,isqrt(h)+1)):
        raise ValueError("need n >= 4, prime h")
    cyclic(n,h,g)
    H = tuple(orbit(n,h))
    m = (h-1)//len(H)
    classes = tuple(tuple((pow(g,i,h)*u)%h for u in H) for i in range(m))
    jumps = tuple((m//q)*(q//2) for q in prime_divisors(m))
    shifts = tuple(pow(g,j,h) for j in jumps)
    binary = m > 1 and m & (m-1) == 0
    gap = m//2 if binary else (m+2)//3
    bound = isqrt(n)+1 if binary else 1 << ((2*n.bit_length()+2)//3)
    return Layout(h,classes,shifts,jumps,gap,bound)


def matrix(n, plan, factor):
    """One field value per coset. The factor is an input to this construction."""
    h = plan.h
    if not check_factor(n,h,factor):
        raise ValueError("bad source factor")
    values = []
    for row in plan.classes:
        f = [0]*h
        f[0] = -len(row)
        for i in row:
            f[i] = 1
        residue = rem(n,f,list(factor))
        if len(residue) > 1:
            raise ValueError("not a scalar")
        values.append(residue[0] if residue else 0)
    m = len(values)
    return [values[i:]+values[:i] for i in range(plan.gap,m)]


def eliminate(n, rows, m):
    """A nonunit pivot is a cheap failure. Do not assume n prime."""
    a = [list(row) for row in rows]
    pivots = []
    for j in range(m):
        k = len(pivots)
        r = next((i for i in range(k,len(a)) if a[i][j]%n),None)
        if r is None:
            continue
        if gcd(a[r][j],n) != 1:
            return None
        a[k],a[r] = a[r],a[k]
        inv = pow(a[k][j],-1,n)
        a[k] = [v*inv%n for v in a[k]]
        for i in range(len(a)):
            if i != k:
                d = a[i][j]
                a[i] = [(v-d*w)%n for v,w in zip(a[i],a[k])]
        pivots.append(j)
    return tuple(pivots),a[:len(pivots)]


def signed(x,n):
    return (x+n//2)%n-n//2


def shorten(n, plan, factor, limit=5000):
    """Bounded search over the free variables. Failure is inconclusive."""
    m = len(plan.classes)
    basis = eliminate(n,matrix(n,plan,factor),m)
    if basis is None:
        return None
    pivots, rows = basis
    free = tuple(i for i in range(m) if i not in pivots)
    # Enumerate by increasing absolute value, without materializing B ~ n^(2/3).
    b = min(plan.bound,limit+1)
    digits = (0,)+tuple(v for x in range(1,b) for v in (x,-x))
    for word in islice(product(digits,repeat=len(free)),limit):
        if not any(word):
            continue
        out = [0]*m
        for i,y in zip(free,word):
            out[i] = y
        for i,row in zip(pivots,rows):
            v = signed(-sum(row[j]*out[j] for j in free),n)
            if abs(v) >= plan.bound:
                break
            out[i] = v
        else:
            if local(n,plan.packet(n,out)):
                return tuple(out)
    return None


def demos():
    for n,h,g in ((29,13,2),(67,17,3),(7,19,2),(47,31,3),(37,19,2),(5,31,3),(47,37,2)):
        p = layout(n,h,g)
        leaf = find(n,h)
        w = shorten(n,p,leaf.f)
        yield n,p,w


if __name__ == "__main__":
    for n,p,w in demos():
        print(n,p.h,len(p.classes),p.jumps,p.gap,p.bound,w,
              bool(w and verify(n,p.packet(n,w))))
