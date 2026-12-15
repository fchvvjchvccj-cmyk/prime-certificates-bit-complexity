"""Selective three-term screen, using 3^6 as the fixed scan radix."""
from dataclasses import dataclass

RAD = 729
POWER = {3**k for k in range(7)}


@dataclass(frozen=True)
class Outcome:
    reject: bool
    scans: int
    label: int

    @property
    def miss_overhead(self):
        return self.label+1

    @property
    def reject_fuel(self):
        if not self.reject:
            raise ValueError("miss needs the continuation")
        return self.label+3


def rounds(b):
    return (b.bit_length()-1)//9+1


def label(b,j):
    return 2*b + (8*(b-1)+5 + j*(12*(b-1)+4) if j else 0)


def triplet(h):
    if h<1:
        raise ValueError("need positive gap")
    return (1<<(2*h))+(1<<h)+1


def changing(k):
    if k<0:
        raise ValueError("need nonnegative index")
    u = 3**k
    x = 1<<u
    return u*(x*x-x+1)


def scan_lengths(a,b):
    """a,b count zeros, not distances between the ones."""
    if min(a,b)<0:
        raise ValueError("negative zero count")
    bad = False
    j = 0
    while True:
        j += 1
        if a%RAD != b%RAD:
            return False,j
        if max(a,b)<RAD:
            return bad or a+1 not in POWER,j
        bad |= a%RAD != RAD-1
        a,b = a//RAD,b//RAD


def scan(n):
    if n<=1 or not n&1:
        raise ValueError("odd input above 1 required")
    b = n.bit_length()
    if n.bit_count()!=3:
        return Outcome(False,0,label(b,0))
    middle = (n-1) & -(n-1)
    gap = middle.bit_length()-1
    hit,j = scan_lengths(gap-1,b-2-gap)
    return Outcome(hit,j,label(b,j))


def columns(n):
    """Independent model of the active-marker runs on the two gaps."""
    b = n.bit_length()
    if n<=1 or not n&1:
        raise ValueError("odd input above 1 required")
    bits = bin(n)[2:][::-1]
    if bits[1:].count("1")!=2:
        return Outcome(False,0,label(b,0))
    live = [True]*(b-1)
    bad = False
    for j in range(1,rounds(b)+1):
        count = mark = 0
        more = False
        gaps = []
        for i,bit in enumerate(bits[1:]):
            if bit == "1":
                gaps.append(count)
                count = 0
                mark += int(live[i])
                live[i] = mark%RAD==0 and live[i]
                continue
            count += int(live[i])
            live[i] = count==RAD
            if live[i]:
                count = 0
                more = True
        if mark not in (0,2) or gaps[0]!=gaps[1]:
            return Outcome(False,j,label(b,j))
        if not more:
            return Outcome(bad or gaps[0]+1 not in POWER,j,label(b,j))
        bad |= gaps[0]!=RAD-1
    raise ArithmeticError("round bound broken")


if __name__ == "__main__":
    for h in (1,3,5,9,19,729,730,changing(2),19*3**8,3**11):
        r = scan(triplet(h))
        print(h,2*h+1,r.reject,r.scans,r.label+3 if r.reject else None)
