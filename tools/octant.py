"""Small frame traces and exact rational budgets for the one-eighth gate."""
from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
import json

if __package__:
    from .exact_race import window
else:
    from exact_race import window


def swap(x: int, target: int) -> int:
    if not 0 <= target < 8 or not 0 <= x < 8:
        raise ValueError("three-bit field required")
    return 0 if x == target else target if x == 0 else x


def encode(k: int, raw: int, target: int, other_tracks: int) -> int:
    """An extension column in low-bit-first order, without the delimiter."""
    if k < 6 or not 0 <= raw < 1 << k or not 0 <= other_tracks < 1 << (4 * k + 1):
        raise ValueError("column out of range")
    head = swap((raw >> 3) & 7, target)
    rest = (raw >> 6) * 8 + (raw & 7)
    return head + (rest << 3) + (other_tracks << k)


def decode(k: int, col: int, target: int) -> tuple[int, int]:
    if k < 6 or not 0 <= col < 1 << (5 * k + 1):
        raise ValueError("column out of range")
    middle = swap(col & 7, target)
    rest = (col % (1 << k)) >> 3
    return ((rest >> 3) << 6) + (middle << 3) + (rest & 7), col >> k


def run_gate(stack: tuple[int, ...]) -> tuple[bool, int, tuple[int, ...]]:
    """Count reads and writes on A. No halt is counted here."""
    if len(stack) < 4 or stack[0] != 1 or any(x not in (0, 1) for x in stack[:4]):
        raise ValueError("expected a nonempty restored sheet")
    tail = stack[1:]
    for count in range(2, 5):
        bit, tail = tail[0], tail[1:]
        if bit:
            return False, count, tail
    for bit in (0, 0, 0, 1):
        tail = (bit,) + tail
    return True, 8, tail


def allowance(b: int, k: int = 16384, c: int = 0) -> dict:
    w = window(b, k, additive=c)
    h, u = w["H"], w["U"]
    raw = w["continuation_limit"] - 8
    values = {}
    for name, s, waste in [
            ("fixed", b * b // 2, Fraction(1, 128)),
            ("rare", 11 * b * b // 20, Fraction(1, 2 * b))]:
        mass = Fraction(1, 8) - waste
        cost = h + Fraction(s + 36, 8)
        g = cost / mass
        if g >= u or s > raw - c:
            raise ArithmeticError("the two verified regimes must fit")
        values[name] = dict(selected_time=s, success_above=str(mass),
                            expected_upper=str(g), generator_slack=str(u - g),
                            verifier_slack=raw - c - s)
    return dict(bits=b, block=k, random_bits=w["d"], H=h, U=u, V=w["V"],
                composite_additive=c, composite_limit=raw, regimes=values)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=131072)
    parser.add_argument("--block", type=int, default=16384)
    parser.add_argument("--additive", type=int, default=0)
    args = parser.parse_args()
    print(json.dumps(allowance(args.bits, args.block, args.additive), indent=2))
