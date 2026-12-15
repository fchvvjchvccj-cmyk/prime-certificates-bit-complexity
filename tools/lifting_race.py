"""Exact small-prime root filtering and Newton lifting for DigitRace."""
from math import gcd, isqrt

if __package__:
    from .digit_race import inputs, equations, close, gate, power_two_local, value
else:
    from digit_race import inputs, equations, close, gate, power_two_local, value


def normalized(poly):
    g = gcd(*poly)
    if not g or len(poly) not in (3,4) or poly[-1] == 0:
        raise ValueError("expected a quadratic or cubic")
    return tuple(c//g for c in poly)


def disc(poly):
    d,c,b,a = tuple(poly)+(0,)*(4-len(poly))
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d


def sole(u,v):
    return 0 if u == 0 else max(0,((-v)//abs(u))*(1 if u > 0 else -1))


def multiple(poly):
    """Each rational root can be checked at the integer quotient."""
    d,c,b,a = tuple(poly)+(0,)*(4-len(poly))
    A = b*b-3*a*c
    G = b*c-9*a*d
    if A == 0:
        return {sole(3*a,b)}
    result = {sole(2*A,G)}
    if a:
        result.add(sole(a*A,b*A-a*G))
    return result


def derivative(poly):
    return tuple(i*poly[i] for i in range(1,len(poly)))


def seeds(poly, m):
    """Any modulus works when every hit is simple."""
    if m < 2:
        raise ValueError("invalid initial modulus")
    slope = [c%m for c in derivative(poly)]
    out = []
    coeff = [c%m for c in poly]
    for r in range(m):
        if value(coeff,r)%m == 0:
            f = value(slope,r)%m
            if gcd(f,m) != 1:
                raise ValueError("singular modular hit")
            out.append((r,pow(f,-1,m)))
    return out


def uncovered(delta):
    """Find a prime avoiding a nonzero discriminant by growing product trees."""
    if not delta:
        raise ValueError("the zero discriminant is handled separately")
    limit = 1 << max(32,abs(delta).bit_length().bit_length()+4)
    start,stop = 2,64
    while start < limit:
        # Only small trial batches need to be built in ordinary cases.
        stop = min(stop,limit)
        sieve = bytearray([1])*stop
        for i in range(2,isqrt(stop-1)+1):
            if sieve[i]:
                sieve[i*i::i] = bytes((stop-1-i*i)//i+1)
        batch = [(p,None,None) for p in range(start,stop) if sieve[p]]
        while len(batch) > 1:
            nxt = []
            for k in range(0,len(batch)-1,2):
                x,y = batch[k:k+2]
                nxt.append((x[0]*y[0],x,y))
            if len(batch)%2:
                nxt.append(batch[-1])
            batch = nxt
        if batch:
            node = batch[0]
            r = delta%node[0]
            if r:
                while node[1] is not None:
                    left,right = node[1:]
                    a = r%left[0]
                    if a:
                        node,r = left,a
                    else:
                        node,r = right,r%right[0]
                return node[0]
        start,stop = stop,2*stop
    raise ArithmeticError("prime avoidance bound contradicted")


def select(poly, trial=37):
    if not 1 <= trial <= 4096:
        raise ValueError("unsupported trial range")
    best = None
    for m in range(2,trial+1):
        try:
            hits = seeds(poly,m)
        except ValueError:
            continue
        if len(hits) <= 3 and (best is None or len(hits) < len(best[1])):
            best = m,hits
            if not hits:
                break
    if best is not None:
        return best
    delta = disc(poly)
    if delta == 0:
        return 0,[]
    m = uncovered(delta)
    return m,seeds(poly,m)


def lift(poly, m, root, inv, limit):
    slope = derivative(poly)
    if m < 2 or value(poly,root)%m or (value(slope,root)*inv-1)%m:
        raise ValueError("uncertified seed")
    count = 0
    while m <= limit:
        m *= m
        root = (root-inv*(value(poly,root)%m))%m
        inv = (inv*(2-inv*(value(slope,root)%m)))%m
        count += 1
    return root%m,count


def roots(poly, limit, trial=37):
    poly = normalized(poly)
    m,hits = select(poly,trial)
    if m == 0:
        raw,rounds = multiple(poly),0
    else:
        if len(hits) > 3:
            raise ArithmeticError("too many modular roots")
        data = [lift(poly,m,r,z,limit) for r,z in hits]
        raw = {x for x,_ in data}
        rounds = max((k for _,k in data),default=0)
    good = sorted(x for x in raw if 0 < x <= limit and value(poly,x) == 0)
    return good,(m,len(hits),rounds)


def global_test(n, f, trial=37):
    d,_,b = inputs(n,f)
    s,t,steps = close(f,d,2*b)
    info = []
    for poly,end in equations(n,f,s,t):
        candidates,trace = roots(poly,end,trial)
        info.append(trace)
        for x in candidates:
            p = f*x+1
            if p*p <= n and n%p == 0:
                return p,steps,info
    return None,steps,info


def verify(n, f, local):
    if not power_two_local(n,f,local):
        return False
    try:
        return global_test(n,f)[0] is None
    except ValueError:
        return False


def large(bits=131072):
    f = gate(bits)
    n = f*((1 << (bits-f.bit_length()))+f//3+12345)+1
    return n,f


def fixtures():
    """Independent baseline for providing the local-order evidence.

    The long powers here are charged to the local stage, not to the
    modular root filter. The verifier receives no expected factor.
    """
    f = 1 << 310
    n = f*((1 << 713)+f//3+14451)+1
    p = f*((1 << 92)+59)+1
    q = f*(f+f//7+289)+1

    def local(z):
        for a in range(2,100):
            w = pow(a,(z-1)//f,z)
            if power_two_local(z,f,w):
                return w
        raise ArithmeticError("missing local witness")

    x,y = local(p),local(q)
    yield n,f,local(n),None
    yield p*q,f,x+p*((y-x)*pow(p,-1,q)%q),p


if __name__ == "__main__":
    for n,f,w,expected in fixtures():
        factor,steps,trace = global_test(n,f)
        if factor != expected or not power_two_local(n,f,w):
            raise ArithmeticError("unexpected local or global outcome")
        print(n.bit_length(),verify(n,f,w),steps,trace,factor and factor.bit_length())
    for budget in (37,2):
        n,f = large()
        print("global only",n.bit_length(),budget,global_test(n,f,budget))
