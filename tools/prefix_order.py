"""Small-input reference for BitRace.ShortOrder.Prefix.

The transcript records arithmetic requests, not two-stack time. Trial division
authenticates retained factors only and is intended for small examples.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
from math import gcd
from typing import Callable, Iterable

if __package__:
    from .short_order import small_prime
else:
    from short_order import small_prime


@dataclass
class Report:
    yes: bool = False
    powers: list[int] = field(default_factory=list)
    certify: list[int] = field(default_factory=list)
    gcd: int | None = None


def prefix(n: int, a: int, factors: Iterable[int],
           auth: Callable[[int], bool] = small_prime) -> Report:
    if n < 0 or a < 0:
        raise ValueError("natural numbers required")
    out = Report()
    if not 0 < a < n:
        return out
    source = iter(factors)
    e, f, c, seen = n-1, 1, 1, False
    cut = (n.bit_length()+1)//2
    while f.bit_length() <= cut:
        if e.bit_length() <= cut:
            return out
        q = next(source, None)
        if q is None or q < 2 or e % q or (e//q) % f:
            return out
        out.powers.append(e//q)
        v = pow(a, e//q, n)
        if v == 1:
            e //= q
            seen = True
        else:
            out.certify.append(q)
            if not auth(q):
                return out
            f *= q
            c = c*(v+n-1) % n
    if not seen:
        out.powers.append(e)
        if pow(a, e, n) != 1:
            return out
    out.gcd = c
    out.yes = gcd(n,c) == 1
    return out


def orders(bits: int) -> dict:
    if bits < 131072:
        raise ValueError("the uniform result requires b >= 131072")
    d = 1 + 3*bits//8
    h = (bits+1)//2 + bits//256
    slack = 26*d - (26*(1+bits.bit_length()) + 13*h + 3*(8532+bits))
    if not (slack > 0 and 2*(d+1) < bits):
        raise ArithmeticError("invalid small-product or exponent bound")
    return dict(bits=bits, random_bits=d, max_unfactored_exponent=bits//256,
                minimum_retained_bits=(bits+1)//2+1, order_exponent=h,
                exponent_slack=slack, failure_strict_upper=f"1/{2*bits}")


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=131072)
    cli.add_argument("--example", type=int, nargs="+", metavar="N")
    args = cli.parse_args()
    if args.example is not None:
        if len(args.example) < 2:
            cli.error("--example needs n, a, then zero or more factor requests")
        n,a,*l = args.example
        data = asdict(prefix(n,a,l))
    else:
        data = orders(args.bits)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
