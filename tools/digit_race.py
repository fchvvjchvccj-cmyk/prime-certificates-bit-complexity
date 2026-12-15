"""A direct residue-class test using stopped Euclid, one quadratic and two cubics."""
import json

if __package__:
    from .class_race import value, fence, checked_gaps, power_two_local
else:
    from class_race import value, fence, checked_gaps, power_two_local


def close(f,d,a):
    if not (0 <= d < f and a > 0):
        raise ValueError("bad multiplier parameters")
    x,y,u,v,z = f,d,0,1,1
    count = 0
    while a*y >= f:
        q,r = divmod(x,y)
        x,y,u,v,z = y,r,v,u+q*v,-z
        count += 1
    if count > 2*a.bit_length() or not 0 < v <= a or (v*d-z*y)%f:
        raise ArithmeticError("invalid Euclidean approximation")
    return v,z*y,count


def gate(bits):
    return 1 << (1+3*((bits+9)//10))


def inputs(n,f):
    if not 1 < f < n or (n-1)%f:
        raise ValueError("missing local divisor")
    e,d = divmod((n-1)//f,f)
    # The smallest legal B also minimizes the required approximation.
    b = (2*e)//f+1
    if 4*b**3 > f:
        raise ValueError("radix has too little room")
    return d,e,b


def equations(n,f,s,t):
    d,e,b = inputs(n,f)
    if not (0 < s <= 2*b and 2*b*abs(t) < f and (s*d-t)%f == 0):
        raise ValueError("invalid short multiplier")
    yield (e,-d,1),d
    for z in ((s*e)%f, (s*e)%f-f):
        coeff = (z-s*e, f*z-t+s*d, -f*t, f*s)
        yield coeff,b


def build(n,f):
    d,_,b = inputs(n,f)
    s,t,count = close(f,d,2*b)
    points = [fence(poly,0,end) for poly,end in equations(n,f,s,t)]
    return s,t,points,count


def inspect(n,f,s,t,points):
    """Check the global sheet only. Return a proper divisor or None."""
    if len(points) != 3:
        raise ValueError("one quadratic and two cubics required")
    for (poly,end),sample in zip(equations(n,f,s,t),points):
        if len(sample) > (5 if len(poly) == 3 else 8) or not checked_gaps(poly,0,end,sample):
            raise ValueError("malformed fence")
        for x in sample:
            p = f*x+1
            if x > 0 and p*p <= n and value(poly,x) == 0 and n%p == 0:
                return p
    return None


def verify(n,f,root,s,t,points):
    if not power_two_local(n,f,root):
        return False
    try:
        return inspect(n,f,s,t,points) is None
    except ValueError:
        return False


def smoke(n,f):
    s,t,points,count = build(n,f)
    factor = inspect(n,f,s,t,points)
    return dict(bits=n.bit_length(),local_bits=f.bit_length(),iterations=count,
                samples=list(map(len,points)),factor_bits=factor and factor.bit_length())


if __name__ == "__main__":
    f = 1 << 18
    p = 3*f+1
    print(json.dumps([smoke(n,f) for n in (p,p*p)]))
