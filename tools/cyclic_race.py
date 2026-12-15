"""Independent digit simulator of the three-track cyclic checker."""
from dataclasses import dataclass
from .packed_race import width,product_steps


def trace_cost(k,n):
    if k < 1 or n < 2:
        raise ValueError("need K>=1 and N>=2")
    return (n+2)*((12*k+8)*n+4)+1


def aligned(k,h,b):
    """Round each coefficient width up to a multiple of the fixed block width."""
    if k<1 or h<2 or b<0:
        raise ValueError("invalid dimensions")
    w = (width(h,b)+k-1)//k*k
    n = h*(w//k)
    return w,n,trace_cost(k,n)


@dataclass(frozen=True)
class Result:
    answer: bool
    steps: int
    sweeps: int


def check(k,n,x,y,z):
    """Simulate on valid prearranged rows. Layout costs outside the strip are excluded."""
    fee = trace_cost(k,n)
    B = 1<<k
    D = B**n
    if not (0 <= x < D and 0 <= y < D and 0 <= z < D-1):
        raise ValueError("outside checked range")
    def digit(t,i):
        return (t>>(k*i)) & (B-1)
    rows = [(digit(x,i),digit(y,i),digit(D-1-z,i),i==0) for i in range(n)]
    phase = "prepare"
    factor = carry = prev = 0
    passes = 0
    while True:
        passes += 1
        if passes > n+2:
            raise ArithmeticError("failed to stop")
        top = pick = 0
        mark, agree = False,True
        out = []
        for a,b,t,m in rows:
            carry,r = divmod(carry+t+factor*b,B)
            top = b if phase=="prepare" else prev
            out.append((a,top,r,mark))
            prev,mark = b,m
            if m:
                pick = a
            agree = agree and (r == B-1)
        rows = out
        if phase=="settle":
            if passes != n+2:
                raise ArithmeticError("wrong clock")
            return Result(agree,fee,passes)
        if phase=="last":
            phase,factor,prev = "settle",0,0
        else:
            phase,factor,prev = "last" if mark else "body",pick,top


if __name__ == "__main__":
    for h in (5,7,11,13,17,19,23,25,26,27,29):
        w,n,fee = aligned(16384,h,65536)
        old = product_steps(16384,h,width(h,65536))[1]
        print(h,w,n,old,fee,11453802336-(158328378+fee))
