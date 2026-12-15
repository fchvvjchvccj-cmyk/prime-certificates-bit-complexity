"""Congruence comparison with only the required quotient blocks."""
from dataclasses import dataclass
from .projective_race import comparison, width
from .accumulate_race import charge


def bill(k,columns,rounds):
    if k<=0 or not 0<rounds<=columns:
        raise ValueError("invalid dimensions")
    return (rounds+1)*((12*k+8)*columns+4)


@dataclass(frozen=True)
class Match:
    equal: bool
    first: int
    second: int
    modulus: int
    mark: int
    rounds: int
    steps: int


def compare(k,columns,rounds,n,x,y):
    """Digit-for-digit simulation of fixed-width cancellation and both end tests."""
    B,D = 1<<k,1<<(columns*k)
    if (n<1 or n>=D or n%2==0 or x<0 or y<0 or x>=D or y+n>D or
            abs(x-y)>=n*B**rounds or not 0<rounds<=columns):
        raise ValueError("outside proved range")
    def digit(a,i):
        return (a>>(k*i))&(B-1)
    rows = [(digit(x,i),digit(y,i),digit(n,i),i==columns-rounds) for i in range(columns)]
    inv = pow(rows[0][2],-1,B)
    active = 0
    while True:
        active += 1
        if active>columns:
            raise ArithmeticError("mark missing")
        a,b,d,_ = rows[0]
        q = (-(a+(B-1)*b)*inv)%B
        stack = []
        carry,mark = 0,False
        for a,b,d,m in rows:
            carry,low = divmod(carry+a+(B-1)*b+q*d,B)
            stack.append((low,b,d,mark))
            mark = m
        rows = []
        for a,b,d,m in reversed(stack):
            rows.append((carry,b,d,m))
            carry = a
        rows.reverse()
        if carry!=0:
            raise ArithmeticError("nonzero discarded digit")
        if mark:
            break
    same = plus = True
    last = 0
    for a,b,d,m in rows:
        last,j = divmod(b+d+last,B)
        same &= a==b
        plus &= a==j
    def value(j,base):
        return sum(row[j]*base**i for i,row in enumerate(rows))
    return Match(same or (plus and last==0),value(0,B),value(1,B),value(2,B),value(3,2),
                 active,bill(k,columns,active))


def total(h,d,b=131072,k=16384,minimum=False):
    i,j,a,c,blocks,product,_ = comparison(h,d,b,k,minimum=minimum)
    w = width(h,a,c)
    if w<=b:
        raise ValueError("n might overlap the guard bit")
    rounds = blocks-b//k
    bank = (h-1)*bill(k,blocks,rounds)
    assert product==charge(k,blocks*h)
    return dict(h=h,degrees=(i,j),slots=blocks,rounds=rounds,product=product,
                comparisons=bank,total=bank+product)


if __name__ == "__main__":
    for h,d in ((11,1),(13,1),(13,2),(17,1),(17,2),(17,4),(19,1),(19,2),(23,1)):
        print(total(h,d,minimum=True))
