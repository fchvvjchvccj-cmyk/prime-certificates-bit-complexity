"""Exact residual budgets for the continuation on a marked word.

Time excludes the final halt, already charged to the prefix. The number
of words can be enormous, so the worksheet leaves 2**d symbolic.
"""
from __future__ import annotations

from fractions import Fraction
import argparse
import json

if __package__:
    from .complete_prefix import bounds
else:
    from complete_prefix import bounds


def window(bits: int, k: int = 16384, additive: int = 0) -> dict:
    if additive < 0:
        raise ValueError("negative slack")
    row = bounds(bits,k,69)
    h,d = row["through_with_dispatch"],row["random_bits"]
    cap = row["V"]+additive+d-1-h
    if cap < 0:
        raise ArithmeticError("prefix does not fit")
    delta = row["U"]-h-cap
    return dict(bits=bits,K=k,H=h,d=d,U=row["U"],V=row["V"],slack=additive,
                continuation_limit=cap,previous_sufficient=row["sufficient_steps"],
                additional_steps=cap-row["sufficient_steps"],
                full_attempt_margin=delta,strict_failure_limit=str(Fraction(delta,row["U"])),
                high_order_route=bits>=8*k+2*additive)


def retry_cost(u: int, h: int, outcomes: list[tuple[bool,int]]) -> Fraction | None:
    """Evaluate a finite complete list of equally likely sampled words."""
    if u <= 0 or h < 0 or not outcomes or len(outcomes) & (len(outcomes)-1):
        raise ValueError("expected a nonempty power-of-two leaf count and valid costs")
    if any(t < 0 for _,t in outcomes):
        raise ValueError("negative time")
    good = sum(ok for ok,_ in outcomes)
    if good == 0:
        return None
    return Fraction(h*len(outcomes)+sum(t for _,t in outcomes),good)


def remaining_gain(u: int, h: int, outcomes: list[tuple[bool,int]]) -> int:
    """Positive exactly when the cost with retries is strictly below u."""
    return (u-h)*len(outcomes)-sum(t+u*int(not ok) for ok,t in outcomes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits",type=int,default=131072)
    parser.add_argument("--block",type=int,default=16384)
    parser.add_argument("--additive",type=int,default=0)
    args = parser.parse_args()
    print(json.dumps(window(args.bits,args.block,args.additive),indent=2))
