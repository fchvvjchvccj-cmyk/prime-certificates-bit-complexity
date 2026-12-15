"""Pairwise folding for the two coefficients of a dyadic cyclotomic norm."""
from math import gcd
from random import Random


def reduce(poly,d):
    """Reduce modulo X^d+1, keeping a dense list in ascending order."""
    a = [0]*d
    for i,c in enumerate(poly):
        a[i%d] += c if i//d%2 == 0 else -c
    return a


def school(u,v):
    """Naive negacyclic convolution, independent of the packed arithmetic."""
    d = len(u)//2
    a,b,c,e = u[::2],u[1::2],v[::2],v[1::2]
    s,t = [0]*(2*d),[0]*(2*d)
    for i in range(d):
        for j in range(d):
            s[i+j] += a[i]*a[j]
            s[i+j+1] -= b[i]*b[j]
            t[i+j] += 2*a[i]*c[j]
            t[i+j+1] -= 2*b[i]*e[j]
    return reduce(s,d),reduce(t,d)


def encode(a,width,offset):
    mid = 1 << (8*width-1)
    raw = b"".join((v+mid).to_bytes(width,"little") for v in a)
    return int.from_bytes(raw,"little")-offset


def decode(z,d,width,offset,mod):
    # First fold the upper digits via X^d = -1. The final modular
    # correction uses a number no more than a few bits above mod.
    total = 8*width*d
    w = (z & (mod-2))-(z >> total)
    val = (w+offset)%mod
    raw = val.to_bytes(d*width,"little")
    mid = 1 << (8*width-1)
    return [int.from_bytes(raw[i:i+width],"little")-mid
            for i in range(0,len(raw),width)]


def packed(u,v):
    d = len(u)//2
    m = max(1,max(map(abs,u)),max(map(abs,v)))
    # Each negacyclic output coefficient has magnitude at most 4*d*m*m.
    width = ((4*d*m*m).bit_length()+1+7)//8
    bits = 8*width
    offset = int.from_bytes((bytes(width-1)+bytes((128,)))*d,"little")
    mod = (1 << (bits*d))+1
    a,b,c,e = [encode(row,width,offset) for row in (u[::2],u[1::2],v[::2],v[1::2])]
    s,t = a*a-((b*b)<<bits),2*(a*c-((b*e)<<bits))
    return decode(s,d,width,offset,mod),decode(t,d,width,offset,mod)


def fold(h,poly,step=packed,trace=None):
    if h < 2 or h & (h-1):
        raise ValueError("order must be a positive power of two, at least two")
    u = reduce([-a for a in poly],h//2)
    v = [1]+[0]*(h//2-1)
    while True:
        if trace is not None:
            trace.append((len(u),max(1,max(map(abs,u)),max(map(abs,v))).bit_length()))
        if len(u) == 1:
            return u[0],v[0]
        u,v = step(u,v)


def passes(n,h,poly):
    if n < 2 or gcd(n,h) != 1:
        return False
    c,d = fold(h,poly)
    return c%n == 0 and gcd(n,d) == 1


def trial(h,mag,seed=311):
    rng = Random(seed)
    f = [rng.randrange(-(1<<mag)+1,1<<mag) for _ in range(h//2)]
    trace = []
    c,d = fold(h,f,trace=trace)
    return dict(h=h,coeff_bits=mag,rounds=len(trace)-1,peak=max(a*b for a,b in trace),
                sum_bits=sum(2*a*b for a,b in trace),result_bits=[abs(c).bit_length(),
                                                                  abs(d).bit_length()])


if __name__ == "__main__":
    for h in (32,128,512,1024,4096):
        print(trial(h,(131072-1)//(h//2)+1))
