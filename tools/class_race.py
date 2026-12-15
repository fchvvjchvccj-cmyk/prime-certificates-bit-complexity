"""Fixed-count residue-class certificate. Verification uses integers only.

The optional FLINT routine searches for polynomials. It is not trusted
and never participates in the integer checker.
"""
from math import comb, gcd


def value(poly, x):
    acc = 0
    for c in reversed(poly):
        acc = acc*x+c
    return acc


def delta(poly):
    """Forward difference P(X+1)-P(X)."""
    return tuple(sum(comb(t,i)*poly[t] for t in range(i+1,len(poly)))
                 for i in range(len(poly)-1))


def tower(poly):
    p = tuple(poly)
    while p and any(p):
        yield p
        p = delta(p)


def fence(poly, lo, hi):
    """Isolate sign crossings by bisection on monotone integer gaps."""
    if not 0 <= lo <= hi or not 1 <= len(poly) <= 17 or not any(poly):
        raise ValueError("invalid polynomial or range")
    result = {lo,hi}
    for row in reversed(list(tower(poly))):
        ordered = sorted(result)
        for u,v in zip(ordered,ordered[1:]):
            a,b = u+1,v-1
            if a > b:
                continue
            left,right = value(row,a),value(row,b)
            if left*right > 0:
                continue
            if left == 0:
                result.add(a)
                continue
            if right == 0:
                result.add(b)
                continue
            while b-a > 1:
                mid = (a+b)//2
                if left*value(row,mid) > 0:
                    a = mid
                else:
                    b = mid
            result.add(b)
    return tuple(sorted(result))


def checked_gaps(poly, lo, hi, samples):
    if (not 1 <= len(samples) <= 138 or not any(poly) or len(poly) > 17
            or samples[0] != lo or samples[-1] != hi or lo > hi):
        return False
    rows = list(tower(poly))
    for u,v in zip(samples,samples[1:]):
        if u >= v:
            return False
        if v > u+1:
            for i,row in enumerate(rows):
                product = value(row,u+1)*value(row,v-1)
                if product < 0 or (i == 0 and product == 0):
                    return False
    return True


def ticket(n, f, a, j, poly):
    if not (0 <= j < 14 and a >= 1 and 1 < n < 1 << (64*a)
            and 1 << (18*a) <= f < n and (n-1)%f == 0
            and len(poly) == 17 and any(poly)):
        return False
    r = (n-1)//f
    bound = 1 << (8*a*(18+j))
    if sum(abs(v) << (a*(j+1)*i) for i,v in enumerate(poly)) >= bound:
        return False
    return all(sum(comb(t,i)*poly[t]*r**(t-i) for t in range(i,17)) % n**(8-i) == 0
               for i in range(8))


def inspect(n,f,a,j,poly,samples):
    """Check a single bin, returning any exposed proper divisor."""
    if not ticket(n,f,a,j,poly):
        raise ValueError("invalid polynomial ticket")
    lo,hi = 1 << (a*j),1 << (a*(j+1))
    if not checked_gaps(poly,lo,hi,samples):
        raise ValueError("invalid sample fence")
    for x in samples:
        d = f*x+1
        if d*d <= n and value(poly,x) == 0 and n%d == 0:
            return d
    return None


def power_two_local(n,f,root):
    """Check the local-order premise for a power of two, with explicit squares."""
    if not (1 < f < n and f & (f-1) == 0 and 0 < root < n and (n-1)%f == 0):
        return False
    x = root
    for _ in range(f.bit_length()-2):
        x = (x*x)%n
    return (x*x)%n == 1 and gcd(x-1,n) == 1


def verify(n,f,root,rows):
    """Specialized full arithmetic check for a power-of-two local factor."""
    if not power_two_local(n,f,root) or len(rows) != 14:
        return False
    a = (n.bit_length()+63)//64
    try:
        return all(inspect(n,f,a,j,poly,samples) is None
                   for j,(poly,samples) in enumerate(rows))
    except ValueError:
        return False


def layout(bits):
    if bits < 704:
        raise ValueError("existence bound starts at 704 bits")
    a = (bits+63)//64
    mag = sum(8*(18+j)-i*(j+1) for j in range(14) for i in range(17))*a
    pos = sum(138*((j+1)*a+1) for j in range(14))
    storage = mag+238+pos+8*14
    assert storage == 46858*a+2282
    return dict(bits=bits,a=a,f_exponent=18*a,max_degree=16,bins=14,root_limit=224,
                sample_limit=1932,coefficient_bits=mag+238,point_bits=pos,
                sheet_bits=storage,with_f_and_r=storage+2*bits)


if __name__ == "__main__":
    print(layout(131072))
