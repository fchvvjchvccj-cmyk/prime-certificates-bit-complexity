"""Unit-scaled partial factors, unequal slot sizes, and exact biased multiplication."""
from math import gcd
from .accumulate_race import charge
from .degree_race import demos,price,prime,middle
from .orbit_race import period


def bits(b,k):
    if k<1 or b<1:
        raise ValueError("positive dimensions required")
    return b-b//(k+1)


def compress(n,poly,limit=4096):
    """Try small denominators. No claim that this short search always succeeds."""
    if n<2 or len(poly)<2 or poly[-1]!=1 or limit<1:
        raise ValueError("expected a nonconstant monic input")
    width = bits(n.bit_length(),len(poly)-1)
    B = 1<<width
    best = None
    score = B
    for a in range(1,min(n,B,limit+1)):
        if gcd(a,n)!=1:
            continue
        v = tuple((a*x+n//2)%n-n//2 for x in poly)
        size = max(map(abs,v))
        if size<score:
            score,best = size,v
    return best


def width(h,a,b):
    return a+b+h.bit_length()+3


def digits(v,h,a):
    B = 1<<a
    if len(v)>h or any(abs(x)>=B for x in v):
        raise ValueError("signed overflow")
    return tuple(x+B for x in v)+(B,)*(h-len(v))


def all_slots(x,y,w):
    """Product in cyclic coordinates. The input bounds are asymmetric."""
    h = len(x)
    if (h==0 or len(y)!=h or min(x)<0 or min(y)<0 or
            max(max(x),max(y))>=1<<w or h*max(x)*max(y)+1>=1<<w):
        raise ValueError("slots may carry")
    def encode(v):
        return sum(c<<(i*w) for i,c in enumerate(v))
    product = encode(x)*encode(y)%((1<<(h*w))-1)
    return tuple((product>>(j*w))&((1<<w)-1) for j in range(h))


def local(n,h,f,g):
    if (n<2 or not prime(h) or gcd(n,h)!=1 or f is None or g is None
            or min(len(f),len(g))<2 or len(f)+len(g)!=h+1 or
            gcd(f[-1],n)!=1 or gcd(g[-1],n)!=1):
        return False
    if period(n,h)%gcd(len(f)-1,h-1):
        return False
    a,b = bits(n.bit_length(),len(f)-1),bits(n.bit_length(),len(g)-1)
    try:
        c = all_slots(digits(f,h,a),digits(g,h,b),width(h,a,b))
    except ValueError:
        return False
    return all(v%n==c[0]%n for v in c[1:])


def comparison(h,d,b=131072,k=16384,minimum=False):
    if k<1 or not prime(h) or not 0<d<h-1 or (h-1)%d:
        raise ValueError("not a proper split")
    i = d if minimum else middle((h-1)//d)*d
    a,c = bits(b,i),bits(b,h-1-i)
    m = (width(h,a,c)+k-1)//k
    return (i,h-1-i,a,c,m,charge(k,m*h),price(k,h,b)[1])


if __name__ == "__main__":
    for n,h,F in demos():
        f,g=compress(n,F.left),compress(n,F.right)
        print(n,h,f,g,local(n,h,f,g))
    for h,d in [(7,1),(11,1),(13,1),(13,2),(13,3),(13,4),(17,1),(17,8)]:
        print(h,d,comparison(h,d),comparison(h,d,minimum=True))
