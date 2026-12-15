"""Exact conditional budgets for the fixed-fraction route."""
from __future__ import annotations

from fractions import Fraction
import argparse
import json

if __package__:
    from .exact_race import window
else:
    from exact_race import window


def estimate(b: int,k: int,r: int,hit: int,miss: int) -> dict:
    if min(hit,miss,r) < 0:
        raise ValueError("times and allowed failures must be nonnegative")
    w = window(b,k)
    h,u = w["H"],w["U"]
    return dict(bits=b,block=k,allowed_failures=r,
                necessary_rate_floor=str(Fraction(645,4*k)),
                assumed_minimum_rate=str(Fraction(1,r+1)),
                fixed=h,success_limit=hit,failed_prime_limit=miss,
                worst_expected=h+hit+r*(h+miss),U=u,
                conditional_F=(h+hit+r*(h+miss)<u),
                sufficient_rate_strict=str(Fraction(h+miss,u-hit+miss))
                if hit < u+miss else None,
                verifier_max=w["continuation_limit"],
                prime_verifier_fits=max(hit,miss)<=w["continuation_limit"])


def tenth(b: int,k: int = 16384) -> dict:
    return estimate(b,k,9,b*b//2,b*b//512)


def fixed_rate(r: int,b: int|None=None,k: int|None=None) -> dict:
    if r < 1:
        raise ValueError("r must be positive")
    bound = max(16384,2832*(r+1))
    if k is None:
        k = bound
    if k < bound:
        raise ValueError("block below sufficient threshold")
    if b is None:
        b = 8*k
    return estimate(b,k,r,b*b//2,b*b//(12*r))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--failure-ratio",type=int)
    cli.add_argument("--bits",type=int)
    cli.add_argument("--block",type=int)
    args = cli.parse_args()
    data = (tenth(131072 if args.bits is None else args.bits,
                  16384 if args.block is None else args.block)
            if args.failure_ratio is None else fixed_rate(args.failure_ratio,args.bits,args.block))
    print(json.dumps(data,indent=2))
