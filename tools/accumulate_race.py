"""Reference sweeps for a wrapped multiply-add returning to its caller."""
from dataclasses import dataclass

from .cyclic_race import aligned


@dataclass(frozen=True)
class Frame:
    x: int
    y: int
    acc: int
    mark: int
    passes: int
    steps: int


def charge(k,n):
    if k<1 or n<2:
        raise ValueError("invalid block geometry")
    return (n+3)*((12*k+8)*n+4)


def run(k,n,x,y,t):
    """No multiplication or division of the full operands in the sweep loop."""
    steps = charge(k,n)
    B = 1<<k
    D = B**n
    if not(0<=x<D and 0<=y<D-1 and 0<=t<D):
        raise ValueError("bad initial frame")
    def digit(v,i):
        return (v>>(k*i)) & (B-1)
    rows = [(digit(x,i),digit(y,i),digit(t,i),i==0) for i in range(n)]
    phase = "prepare"
    carry = factor = prev = passes = 0
    while True:
        passes += 1
        if passes>n+3:
            raise ArithmeticError("failed to stop")
        high = pick = 0
        mark, agree = phase=="normalize",True
        out = []
        for a,b,r,m in rows:
            carry,low = divmod(carry+r+factor*b,B)
            high = prev if phase in ("body","last") else b
            out.append((a,high,low,mark))
            prev,mark = b,m
            if m:
                pick = a
            agree = agree and low==B-1
        rows = out
        if phase=="normalize":
            break
        if phase=="settle":
            if agree:
                carry = 1
            phase = "normalize"
        elif phase=="last":
            phase,factor = "settle",0
        else:
            phase,factor,prev = ("last" if mark else "body"),pick,high
    def val(which,b):
        return sum(int(row[which])*(b**i) for i,row in enumerate(rows))
    return Frame(val(0,B),val(1,B),val(2,B),val(3,2),passes,steps)


if __name__ == "__main__":
    for h in (5,7,11,13,17,19,23,26,27):
        w,n,check = aligned(16384,h,65536)
        t = charge(16384,n)
        print(h,w,n,t,t-check,11453802336-158328378-t)
