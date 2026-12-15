"""Check the two-ninths cutoff and small examples of fiber cancellation."""
from __future__ import annotations

from argparse import ArgumentParser
from math import gcd
import json

if __package__:
    from .short_seeds import profile
else:
    from short_seeds import profile


def reduced(bits: int) -> dict:
    prev = profile(bits)
    r, c = bits.bit_length(), (bits+2)//3
    s = 1 << r
    a = 2*(c+r+5)//3+1
    u = c+r+1-a
    span = a*(s-1) - 2*s*(u+4)
    products = 14*a - 153 - 8*c
    if not (0 <= u and 2*r < a <= c and span >= 0 and products > 0
            and 2*bits < 9*a <= 2*bits+6*r+43 and a+u > c+r
            and a < prev["T_exponent"]):
        raise ArithmeticError("cutoff proof failed")
    return dict(bits=bits, third=c, T_exponent=a, U_exponent=u,
                span_slack=span, product_slack=products,
                prior_exponent=prev["T_exponent"],
                previous_saving=prev["T_exponent"]-a,
                original_saving=c+1-a)


def powers(m: int, g: int) -> set[int]:
    if m < 2 or gcd(m, g) != 1:
        raise ValueError("expected a unit")
    out, v = set(), 1
    while v not in out:
        out.add(v)
        v = v*g % m
    return out


def units(m: int) -> set[int]:
    return {i for i in range(1, m) if gcd(i, m) == 1}


def primitive_obstruction(m: int, g: int) -> bool:
    return (powers(m, g) != units(m)
            and all(powers(d, g) == units(d) for d in range(2, m) if not m % d))


def contrast(m: int, g: int, u: int) -> list[int]:
    if not 2 <= m <= 256 or gcd(m, u) != 1:
        raise ValueError("use a small modulus and a unit")
    group = powers(m, g)
    return [int(x in group) - int((u*x) % m in group) for x in range(m)]


def product_count(t: int) -> int:
    if not 1 <= t <= 1024:
        raise ValueError("intended for small tests only")
    return len({a*b for a in range(1, t+1) for b in range(1, t+1)})


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("bits", type=int, nargs="*", default=[2048, 4096, 131072])
    print(json.dumps([reduced(b) for b in cli.parse_args().bits], indent=2))
