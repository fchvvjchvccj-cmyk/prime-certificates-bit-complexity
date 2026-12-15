"""Exact exponent checks for simultaneous coverage of the signed test."""
from __future__ import annotations

import argparse
import json
from math import gcd
from itertools import product


def room(bits: int, j: int, k: int, fee: int) -> int:
    if min(bits,k) < 1 or min(j,fee) < 0:
        raise ValueError("invalid parameters")
    top = (bits+1)//2+j
    return k*bits - k*(44+13*bits.bit_length()+top) - 3*(fee+bits)


def supported(bits: int) -> dict:
    if bits < 2048:
        raise ValueError("current explicit bounds require at least 2048 bits")
    if bits < 4096:
        k,fee,j = 10,447,bits//32
    elif bits < 131072:
        k,fee,j = 10,447,bits//10
    else:
        k,fee,j = 13,8532,bits//4
    w = 1+3*bits//8
    top = (bits+1)//2+j
    lift = max(0,3*(w+4)+1-bits)
    slack = room(bits,j,k,fee)
    if slack <= 0 or 2*(w+4) > bits or 3*(w+4) > lift+bits-1:
        raise ArithmeticError("coverage proof preconditions not met")
    return dict(bits=bits,random_bits=w,cofactor_exponent=j,order_exponent=top,
                quotient_exponent=lift,divisor_power=k,fee=fee,exponent_slack=slack,
                arithmetic_maximum_j=j+(slack-1)//k,
                strict_failure_bound=f"1/{2*bits}")


def start(r: int) -> int:
    if not 2 <= r <= 4096:
        raise ValueError("worksheet supports denominators 2 through 4096")
    k = 6*r
    return 2048+(13*k)**2+45*k+3*k*k*(1<<k)


def order(a: int,p: int) -> int:
    if p < 2 or gcd(a,p) != 1:
        raise ValueError("expected a unit")
    x = 1
    for d in range(1,p):
        x = x*a % p
        if x == 1:
            return d
    raise ArithmeticError("no multiplicative order")


def light_products(p: int,h: int,scale: int,bound: int,cap: int) -> int:
    """Check all light classes on a small input, including products above p."""
    if not 0 < scale < p or not 1 < h < p or min(bound,cap) < 1:
        raise ValueError("bad sample")
    groups = {}
    for x in range(1,h):
        d = order(x*scale,p)
        if d <= cap and sum(x%q == 0 for q in range(1,x+1)) <= bound:
            groups.setdefault(d,[]).append(x)
    total = sum(len(l) for l in groups.values())
    q = (h**3+p-1)//p
    for d,l in groups.items():
        seen = {}
        for x,y,z in product(l,repeat=3):
            m = x*y*z
            t = m*scale**3 % p
            if pow(t,d,p) != 1 or m//p >= q or seen.get((m//p,t),m) != m:
                raise ArithmeticError("bad triple residue")
            seen[(m//p,t)] = m
        if len(seen) > q*d or len(l)**3 > bound**5*(q*d):
            raise ArithmeticError("class bound failed")
    tau = sum((p-1)%i == 0 for i in range(1,p))
    if total**3 > tau**3*bound**5*q*cap:
        raise ArithmeticError("sum over classes failed")
    return total


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits",type=int,default=131072)
    args = cli.parse_args()
    print(json.dumps(supported(args.bits),indent=2))
