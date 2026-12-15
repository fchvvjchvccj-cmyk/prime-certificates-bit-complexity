"""Small exact witnesses and cost bounds for the affine grid.

The executable model is deliberately bounded. Python operations, inverses
and gcds do not represent the two-stack time of a candidate job.
"""
from __future__ import annotations

from argparse import ArgumentParser
from math import gcd
import json


def profile(bits: int) -> dict:
    if bits < 2048:
        raise ValueError("the uniform estimate starts at 2048 bits")
    d = 1 + 3 * bits // 8
    h = (bits + 3) // 4
    span = d + 4 + h
    miss = bits // 32
    slack = 8 * d - (8 * (miss + h + 2) + 153 + span)
    if slack <= 0 or span > bits - 1 or bits.bit_length() + 6 > miss:
        raise ArithmeticError("proof precondition failed")
    return dict(bits=bits, random_bits=d, side_exponent=h, product_bits=span,
                exponent_slack=slack, miss_exponent=miss, guard_failures_at_most=12,
                total_failure_below=f"1/{2 * bits}", pairs_more_than=f"2^{2 * h}")


def word(n: int, w: int, k: int) -> tuple[int, int, int]:
    """Raw marked x, radix reduced modulo n, and H."""
    if n <= 1 or k <= 0:
        raise ValueError("n > 1 and a positive block width required")
    b = n.bit_length()
    d = 1 + 3 * b // 8
    if not 0 <= w < (1 << d):
        raise ValueError("word out of range")
    return (8 * ((1 << d) + w) + 3,
            pow(2, k * ((b + k + 1) // k), n), 1 << ((b + 3) // 4))


def check(n: int, x: int, r: int, h: int, batch: int = 64) -> bool:
    """Evaluate pairs by additions, reduce each block and test its gcd."""
    if batch <= 0 or min(x, r, h) < 0:
        raise ValueError("invalid parameters")
    if n <= 1 or n >= h**4 or gcd(r, n) != 1:
        return False
    if h > 1024:
        raise ValueError("large grids are not suitable for explicit evaluation")
    a, acc, count = 0, 1, 0
    for _ in range(h):
        a = (a + x) % n
        b = 0
        for _ in range(h + 1):
            acc = acc * (a + b) * (a - b) % n
            count += 1
            if count == batch:
                if gcd(n, acc) != 1:
                    return False
                count, acc = 0, 1
            b = (b + r) % n
    return gcd(n, acc) == 1


def cut(n: int, x: int, r: int, h: int) -> tuple[tuple[int, int] | None, int]:
    """Full-modulus rejection probe. Absence cannot justify acceptance."""
    if n <= 1 or not 0 <= h < n or gcd(r, n) != 1:
        raise ValueError("requires a unit and 0 <= H < n")
    u, v, a, b = n, x * pow(r, -1, n) % n, 0, 1
    sign = 1
    steps = 0
    while b <= h and v > h:
        if steps >= 2 * h.bit_length():
            raise ArithmeticError("quotient step limit exceeded")
        steps += 1
        q, rem = divmod(u, v)
        u, v, a, b = v, rem, b, a + q * b
        sign = -sign
    if not (u * b + v * a == n and u > h and 0 <= a <= b and (v <= h or b > h)
            and (x * b - sign * r * v) % n == 0):
        raise ArithmeticError("invalid Euclidean cut")
    return ((b, sign * v) if b <= h else None), steps


def exact_collision(n: int, x: int, r: int, h: int) -> tuple[int, int] | None:
    return cut(n, x, r, h)[0]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", type=int, nargs="*", default=[2048, 4096, 131072])
    print(json.dumps([profile(b) for b in parser.parse_args().bits], indent=2))
