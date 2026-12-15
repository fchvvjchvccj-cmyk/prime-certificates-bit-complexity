"""Use either sign of the input and test the positive variable p-1."""
from math import isqrt
import json

if __package__:
    from .orbit_race import find, Join, combined
    from .digit_race import close
    from .lifting_race import roots
else:
    from orbit_race import find, Join, combined
    from digit_race import close
    from lifting_race import roots


def threshold(bits):
    if bits < 65:
        raise ValueError("the uniform threshold starts at 65 bits")
    return 1 << (2+3*((bits+9)//10))


def digits(n,f):
    if n < 2 or f < 8:
        raise ValueError("out of range")
    sign = 1 if n%f == 1 else -1
    r,rem = divmod(sign*n-1,f)
    if rem:
        raise ValueError("input is not congruent to either signed unit")
    e = (r+f//2)//f
    d = r-f*e
    b = 8*abs(e)//f+1
    if 8*b**3 > f:
        raise ValueError("carry window too large")
    return sign,d,e,b


def transform(poly,f,u):
    if u not in (-1,1):
        raise ValueError("invalid sign")
    d,c,b,a = tuple(poly)+(0,)*(4-len(poly))
    t = u-1
    A,B,C,D = a,b*f,c*f*f,d*f**3
    out = (A*t**3+B*t*t+C*t+D, (3*A*t*t+2*B*t+C)*u,
           (3*A*t+B)*u*u,A*u**3)
    return out if a else out[:-1]


def cases(n,f):
    sign,d,e,b = digits(n,f)
    s,t,count = close(f,d%f,2*b)
    c = (s*e)%f
    plan = [(e,-d,1)]
    for z in (c,c-f):
        plan.append((z-s*e,f*z-t+s*d,-f*t,f*s))
    return plan,dict(sign=sign,d=d,e=e,B=b,s=s,t=t,euclid=count)


def search(n,f,trial=37):
    polys,out = cases(n,f)
    out["tests"] = []
    for i,poly in enumerate(polys):
        for u in (1,-1):
            choices,trace = roots(transform(poly,f,u),isqrt(n),trial)
            out["tests"].append((i,u,trace))
            for x in choices:
                p = x+1
                if p*p <= n and n%p == 0:
                    return p,out
    return None,out


def verify(n,plan):
    try:
        f,_ = combined(n,plan)
        return search(n,f)[0] is None
    except ValueError:
        return False


def demo(n):
    return Join(find(n,12,n),find(n,20,n))


def large(sign,bits=131072):
    if sign not in (-1,1):
        raise ValueError("a sign is required")
    f = threshold(bits)
    return f*((1 << (bits-f.bit_length()))+f//5+54321)+sign,f


if __name__ == "__main__":
    for n in (4021,3659,10919,10679,3721):
        plan = demo(n)
        f,_ = combined(n,plan)
        divisor,info = search(n,f)
        print(json.dumps(dict(n=n,modulus=f,accepted=verify(n,plan),divisor=divisor,
                              last=info["tests"][-1])))
    for sign in (1,-1):
        n,f = large(sign)
        divisor,info = search(n,f)
        print(json.dumps(dict(global_only=True,bits=n.bit_length(),sign=sign,
                              euclid=info["euclid"],tests=info["tests"])))
