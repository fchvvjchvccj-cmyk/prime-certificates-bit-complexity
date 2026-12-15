"""Residue guard piggybacked on the existing low-first five-track setup."""
from math import gcd
from .brief_race import prefix


def watch(n,m,k):
    """Read exactly the same preallocated limbs, including the padding."""
    if min(k,m)<1 or n<0:
        raise ValueError("invalid word")
    limbs = (n.bit_length()+k+1)//k
    x,pow2 = 0,1%m
    mask = (1<<k)-1
    for _ in range(limbs):
        x = (x+pow2*(n&mask)) % m
        pow2 = (pow2<<k) % m
        n >>= k
    if n:
        raise ArithmeticError("missing limb")
    return x


def kill(n,m,k,M):
    """For this helper, use the sufficient size guard m.size < M."""
    if m<1 or k<1 or m.bit_length()>=M:
        raise ValueError("unsafe fixed modulus")
    return n.bit_length()>=M and n%2==1 and gcd(watch(n,m,k),m)!=1


def bill(bits=131072,k=16384):
    costs = prefix(bits,0,k)
    limbs = (bits+k+1)//k
    sweep = (20*k+8)*limbs+4
    saved = (5*limbs+5)*sweep
    return dict(sweep=sweep, fixed_saving=saved, hit=costs["common"]-saved,
                miss_prefix=costs["common"], verifier_hit=costs["common"]-saved+1)


if __name__ == "__main__":
    print(bill())
