"""Arithmetic and loaded-frame costs for the marked base and power-13 guard.

This calculator uses modular inverses to cross-check the mathematical
interpretation. The Montgomery circuit starts from the raw physical word.
"""
from __future__ import annotations

import argparse
import json
from math import gcd


def marked(word: int, d: int) -> int:
    if d < 0 or word < 0 or word.bit_length() > d:
        raise ValueError("word must fit the selected width")
    return 8*((1 << d)+word)+3


def profile(b: int, k: int = 16384) -> dict:
    if k < 16384 or b < 8*k:
        raise ValueError("expected K >= 16384 and b >= 8*K")
    d, blocks = 1+3*b//8, (b+k+1)//k
    action = (20*k+8)*blocks**2 + (20*k+12)*blocks + 6
    clock = 5*action+1
    roundtrip = 4*(5*k+2)*blocks+4
    guard = 5*(blocks+1)*roundtrip + roundtrip
    if guard != (5*blocks+6)*((20*k+8)*blocks+4):
        raise ArithmeticError("guard trace length mismatch")
    if k*blocks < b+2 or 64*max(clock,guard) > b*b or 2*(d+4) > b-1:
        raise ArithmeticError("clock or frame invariant failed")
    return dict(bits=b, random_bits=d, physical_bits=d+4, K=k, limbs=blocks,
                replay_fixed=2*b+2*d+7, generation_fixed=2*b+3*d+6,
                power_actions=5, loaded_power_clock=clock,
                loaded_power_ceiling=b*b//64, unrolled_guard_clock=guard,
                roundtrip=roundtrip, guard_ceiling=b*b//64)


def ladder(n: int, raw: int, r: int) -> int:
    """Run exponents 1,2,3,6,12,13 using non-normalized Montgomery outputs."""
    if n < 3 or n % 2 != 1 or r < 4*n or r & (r-1) or not 0 < raw < n:
        raise ValueError("expected odd n, a proper base and a power-of-two radix >= 4n")
    coeff = -pow(n,-1,r)
    t = raw
    for multiply in (False,True,False,False,True):
        value = t*(raw if multiply else t)
        q = value*coeff % r
        t,rem = divmod(value + q*n,r)
        if rem or not 0 <= t < 2*n:
            raise ArithmeticError("bad Montgomery reduction")
    return t


def compare(n: int, x: int, r: int) -> dict:
    t = ladder(n,x,r)
    a = x*pow(r,-1,n) % n
    if (t-pow(a,12,n)*x) % n:
        raise ArithmeticError("output does not represent the thirteenth power")
    if t >= x+n:
        raise ArithmeticError("the final right operand should bound the result")
    reject = t == x
    low = pow(a,12,n) == 1
    if (low and not reject) or (gcd(x,n) == 1 and reject != low):
        raise ArithmeticError("incorrect guard")
    return dict(n=n, raw=x, decoded=a, radix=r, result=t,
                guard_reject=reject, order_divides_12=low)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=131072)
    cli.add_argument("--block", type=int, default=16384)
    args = cli.parse_args()
    print(json.dumps(profile(args.bits,args.block), indent=2))
