"""Multiple independent signs, checked from a common stock of norm witnesses."""
from dataclasses import dataclass
from math import gcd,lcm,prod,isqrt

if __package__:
    from .character_race import jacobi, supports, totient, check_norm, short_pair
    from .orbit_race import clean,period
    from .centred_race import search
else:
    from character_race import jacobi, supports, totient, check_norm, short_pair
    from orbit_race import clean,period
    from centred_race import search


@dataclass(frozen=True)
class Recipe:
    used: tuple
    top: int = 1
    bottom: int = 1


@dataclass(frozen=True)
class Basis:
    h: int
    ds: tuple
    units: tuple
    plans: tuple


@dataclass(frozen=True)
class Join:
    left: object
    right: object
    request: tuple | None = None


def claim(n,stock,r,d):
    if len(set(r.used)) != len(r.used) or not all(0<=i<len(stock) for i in r.used):
        return False
    return (gcd(n,r.bottom)==1 and
            r.bottom*r.bottom*d == r.top*r.top*prod(stock[i][0] for i in r.used))


def valid_stock(n,stock):
    return all(check_norm(n,d,w) for d,w in stock)


def inspect(n,stock,g):
    """Call only after checking the stock for the current input."""
    if isinstance(g,Basis):
        h,r = g.h,len(g.ds)
        if h<2 or gcd(h,n)!=1 or len(g.units)!=r or len(g.plans)!=r:
            raise ValueError("invalid dimensions")
        order = period(n,h)
        if totient(h) != (1<<r)*order:
            raise ValueError("wrong unit index")
        for i,(d,u,plan) in enumerate(zip(g.ds,g.units,g.plans)):
            if (not supports(h,d) or jacobi(d,n)!=1 or u<=0 or u%2==0 or gcd(u,h)!=1
                    or not claim(n,stock,plan,d)):
                raise ValueError("invalid character or norm recipe")
            for j,e in enumerate(g.ds):
                if jacobi(e,u) != (-1 if j==i else 1):
                    raise ValueError("the proposed signs are not dual")
        return h,order
    if not isinstance(g,Join):
        raise ValueError("unknown node")
    h,a = inspect(n,stock,g.left)
    k,b = inspect(n,stock,g.right)
    overlap = period(n,gcd(h,k))
    if g.request is not None:
        d,e,r = g.request
        if not (supports(h,d) and supports(k,e) and jacobi(d,n)==jacobi(e,n)==-1
                and claim(n,stock,r,d*e)):
            raise ValueError("bad joint sign")
        overlap = lcm(overlap,2)
    if overlap%gcd(a,b):
        raise ValueError("period alignment missing")
    return lcm(h,k),lcm(a,b)


def verify(n,stock,g):
    if n < 3 or not n%2 or not valid_stock(n,stock):
        return False
    try:
        h,_ = inspect(n,stock,g)
        if h > isqrt(n):
            return clean(n,h)
        return search(n,h)[0] is None
    except ValueError:
        return False


def dual(h,ds):
    """One scan of odd units finds all required test columns, if present."""
    slots = {}
    for u in range(1,2*h,2):
        if gcd(u,h)!=1:
            continue
        signs = [jacobi(d,u) for d in ds]
        if signs.count(-1)==1 and signs.count(1)==len(ds)-1:
            slots.setdefault(signs.index(-1),u)
            if len(slots)==len(ds):
                break
    return tuple(slots[i] for i in range(len(ds)))


def demo(n,h,ds):
    stock = tuple((d,short_pair(n,d)) for d in ds)
    basis = Basis(h,ds,dual(h,ds),tuple(Recipe((i,)) for i in range(len(ds))))
    return stock,basis


if __name__ == "__main__":
    for n,h,ds in ((97,24,(-1,2,-3)),(409,120,(-1,2,-3,5)),(121,24,(-1,2,-3))):
        stock,basis = demo(n,h,ds)
        print(n,h,stock,basis.units,verify(n,stock,basis))
