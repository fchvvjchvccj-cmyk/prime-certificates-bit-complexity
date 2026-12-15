"""Exact rational consequences of the scanner clock on a large prime.

The probability and expected-cost conclusions are conditional on strict F.
A large high-order success set additionally requires high-order coverage.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import json

if __package__:
    from .complete_prefix import bounds
else:
    from complete_prefix import bounds


def thresholds(b: int, k: int = 16384) -> dict:
    if k < 16384 or b < 8*k:
        raise ValueError("expected K >= 16384 and b >= 8*K")
    row = bounds(b,k,2)
    a = Fraction(215,2*k)
    fixed = row["through_with_dispatch"]
    lower = a*b*b+28*b
    if fixed < lower:
        raise ArithmeticError("fixed bill too small")
    mean = (Fraction(2,3)-a)*b*b - 20*b
    full = Fraction(1,3)+a+Fraction(35,2*b)
    compressed = Fraction(3,2)*a+Fraction(55,2*b)
    signed = (Fraction(1,3)+a)*b*b+Fraction(35,2)*b+1
    if row["U"]-fixed > mean:
        raise ArithmeticError("mean budget ordering")
    return dict(bits=b,K=k,known=fixed,U=row["U"],V=row["V"],
                minimum_fixed=str(lower),mean_strict_upper=str(mean),
                full_strict_fraction=str(full),compressed_strict_fraction=str(compressed),
                high_signed_saving=str(signed),
                full_percent=round(100*float(full),8),
                compressed_percent=round(100*float(compressed),8))


def fraction_at_price(bits: int, k: int, price: Fraction) -> Fraction:
    if price <= 0:
        raise ValueError("positive continuation price required")
    row = thresholds(bits,k)
    return 1-Fraction(1,2*bits)-Fraction(row["mean_strict_upper"])/price


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits",type=int,default=131072)
    cli.add_argument("--block",type=int,default=16384)
    args = cli.parse_args()
    print(json.dumps(thresholds(args.bits,args.block),indent=2))
