"""Independent integer checks of the ShortOrder bounds and timing transfer.

These finite checks do not establish primality of arbitrary inputs and do not
implement the machine backend. Run with --bits b for a timing worksheet.
"""
from __future__ import annotations

import argparse
import json
from math import isqrt
from fractions import Fraction

if __package__:
    from .bit_race_costs import costs
else:
    from bit_race_costs import costs


def small_prime(n: int) -> bool:
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def fee(p: int) -> int:
    """Minimum bit fee, computed independently of the Lean step function."""
    if p < 2:
        raise ValueError("the prime base must be at least 2")
    # At e=11 the ratio to the next term is at most (13/12)^8/2 < 1.
    if 13**8 >= 2*12**8:
        raise ArithmeticError("invalid tail estimate")
    # The smallest c >= 0 with m <= 2**c * d is the bit length of (m-1)//d.
    return max((((e+1)**8-1)//p**e).bit_length() for e in range(12))


def parameters(b: int) -> tuple[int, int, int]:
    if b <= 0:
        raise ValueError("positive bit length required")
    d = 1 + 3*b//8
    r = (b+2)//3
    room = 16*d - (16*(1+b.bit_length()) + 8*r + 3*(153+b))
    return d, r, room


def sheet(b: int, a: int = 0) -> dict:
    """All rates for generation are conditional on the coverage and E2 hypotheses."""
    if b < 2048 or a < 0:
        raise ValueError("expected b >= 2048 and nonnegative additive overhead")
    d, r, room = parameters(b)
    if not (2*(d+1) <= b-1 and room > 0):
        raise ArithmeticError("insufficient room for the integer counting argument")
    u, v, _ = costs(b)
    gen, ver = 2*b + 3*d + 3, 2*b + 2*d + 4
    max_work = v+a-1-ver
    expected = Fraction((gen+max_work)*2*b, 2*b-1)
    return dict(bits=b, random_bits=d, base_bits=d+1, radius=r,
                exponent_slack=room, failure_strict_upper=f"1/{2*b}",
                U=u, V=v, additive=a, generator_fixed=gen, verifier_fixed=ver,
                max_backend=max_work, conditional_expected_upper=str(expected),
                sufficient_start=2048+2*a, applies=b >= 2048+2*a,
                expected_below_U=expected < u)


def check_small(p: int, h: int) -> tuple[int, int, int]:
    """Exhaust all bases 1..h-1 for a small prime p. Check each order class."""
    if not small_prime(p) or not 1 < h or h*h > p:
        raise ValueError("expected a prime p and 1 < h <= sqrt(p)")
    counts = [0]*p
    for i in range(1, p):
        for j in range(i, p, i):
            counts[j] += 1
    cap = max(counts)
    classes: dict[int, list[int]] = {}
    for x in range(1, h):
        y, order = x, 1
        while y != 1 and order < p:
            y = y*x % p
            order += 1
        if y != 1 or (p-1) % order:
            raise ArithmeticError("bad order")
        if order**3 <= p:
            classes.setdefault(order, []).append(x)
    for order, group in classes.items():
        freq: dict[int, int] = {}
        for x in group:
            for y in group:
                m = x*y
                if m >= p or pow(m, order, p) != 1:
                    raise ArithmeticError("integer product outside the root set")
                freq[m] = freq.get(m, 0) + 1
        if len(freq) > order or any(f > counts[m] for m, f in freq.items()):
            raise ArithmeticError("root or fiber bound failed")
    bad = sum(map(len, classes.values()))
    bound = (1 << ((p.bit_length()+2)//3))*cap**3
    if len(classes) > counts[p-1] or bad*bad > bound:
        raise ArithmeticError("small-order bound failed")
    return bad, len(classes), bound


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=2048)
    cli.add_argument("--overhead", type=int, default=0)
    args = cli.parse_args()
    try:
        row = sheet(args.bits, args.overhead)
    except ValueError as exc:
        cli.error(str(exc))
    row["total_minimum_fee"] = sum(fee(p) for p in range(2, 256) if small_prime(p))
    print(json.dumps(row, indent=2))


if __name__ == "__main__":
    main()
