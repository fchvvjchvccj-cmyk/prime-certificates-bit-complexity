"""Coefficient-limited local relations and an exact rational rounding experiment."""
from fractions import Fraction
from itertools import product
from math import floor
import json

if __package__:
    from .norm_race import cyclo, trim, check, verify, divide
    from .class_race import value
else:
    from norm_race import cyclo, trim, check, verify, divide
    from class_race import value


def layout(bits,h):
    if bits <= 0 or h <= 0:
        raise ValueError("positive bit length and order required")
    d = len(cyclo(h))-1
    a = (bits-1)//d+1
    limit = 2*d*((1<<a)-1)+h+2
    return dict(bits=bits,h=h,degree=d,block=a,maximum_degree=2*h,
                magnitude_bits=limit.bit_length(),width_bound=a+h.bit_length()+2)


def possible_size(n,h,f):
    """Necessary bound below the cyclotomic degree."""
    a = trim(list(f))
    d = len(cyclo(h))-1
    if not a:
        return d == 1
    if len(a) > d:
        return True
    m = sum(map(abs,a))
    # Avoid ever forming an integer much larger than n.
    z = 1
    while d:
        if d%2:
            z *= m
            if z >= n:
                return True
        d //= 2
        if d:
            m = min(n,m*m)
    return z >= n


def sparse(h):
    """Sum of the short geometric series for the prime divisors."""
    a = [0]*h
    k = h
    for p in range(2,h+1):
        if k%p == 0:
            for j in range(p):
                a[(h//p)*j] += 1
            while k%p == 0:
                k //= p
    return a


def convolve(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[i+j] += x*y
    return v


def solve(f,s,h,r):
    """Solve U*f+V*s = X-r modulo X^h-1, by exact elimination."""
    if h < 2 or len(f) > h or len(s) > h:
        raise ValueError("invalid matrix dimensions")
    f = list(f)+[0]*(h-len(f))
    s = list(s)+[0]*(h-len(s))
    matrix = []
    for i in range(h):
        rhs = -r if i == 0 else int(i == 1)
        matrix.append([Fraction(v[(i-j)%h]) for v in (f,s) for j in range(h)]+[Fraction(rhs)])
    pivots = []
    for j in range(2*h):
        i = len(pivots)
        p = next((k for k in range(i,h) if matrix[k][j]),None)
        if p is None:
            continue
        matrix[i],matrix[p] = matrix[p],matrix[i]
        row = [x/matrix[i][j] for x in matrix[i]]
        for k in range(h):
            if k == i or not matrix[k][j]:
                continue
            c = matrix[k][j]
            matrix[k] = [x-c*y for x,y in zip(matrix[k],row)]
        matrix[i] = row
        pivots.append(j)
        if len(pivots) == h:
            break
    if len(pivots) != h:
        raise ArithmeticError("missing rank")
    ans = [Fraction(0)]*(2*h)
    for j,row in zip(pivots,matrix):
        ans[j] = row[-1]
    return ans[:h],ans[h:]


def recover(p,h,r,f):
    """Input r is a known witness in this existence experiment."""
    f = trim(list(f))
    d = len(cyclo(h))-1
    if h < 2 or not 0 < r < p or not f or len(f)>d or value(cyclo(h),r)%p or value(f,r)%p:
        raise ValueError("no initial relation at the chosen primitive root")
    s = sparse(h)
    a,b = solve(f,s,h,r)
    w = [-r,1]+[0]*(2*h-3)
    z = w[:]
    for mul,v in ((a,f),(b,s)):
        for j,x in enumerate(convolve(mul,v)):
            z[j] -= x
        for j,x in enumerate(convolve(list(map(floor,mul)),v)):
            w[j] -= x
    c,rem = divide(z,[-1]+[0]*(h-1)+[1])
    if rem:
        raise ArithmeticError("identity failed")
    for j,x in enumerate(c):
        w[j] += floor(x)
        w[j+h] -= floor(x)
    bound = (len(f)+d)*max(map(abs,f))+h+2
    for i in range(d):
        result = w[:]
        for j,x in enumerate(f):
            result[j] += i*x
        result = tuple(trim(result))
        if check(p,h,result):
            if max(map(abs,result)) > bound or value(result,r)%p:
                raise ArithmeticError("wrong isolation")
            return result,i
    raise ArithmeticError("no isolating scalar found")


def initial(p,h,r):
    """A tiny pigeonhole example. Time can be exponential in bit length."""
    d = len(cyclo(h))-1
    H = 1 << ((p.bit_length()-1)//d+1)
    seen = {}
    for row in product(range(H),repeat=d):
        k = value(row,r)%p
        if k in seen:
            return tuple(trim([x-y for x,y in zip(row,seen[k])]))
        seen[k] = row
    raise ArithmeticError("no collision")


def report(p,h,r):
    f = initial(p,h,r)
    w,i = recover(p,h,r,f)
    return dict(p=p,h=h,r=r,first=f,already_unique=check(p,h,f),choice=i,
                isolated=w,global_ok=verify(p,{h:w}))


if __name__ == "__main__":
    for a,b,x in ((53,13,15),(53,13,46),(151,25,50)):
        print(json.dumps(report(a,b,x)))
    for h in (32,128,512,1024,4096):
        print(json.dumps(layout(131072,h)))
