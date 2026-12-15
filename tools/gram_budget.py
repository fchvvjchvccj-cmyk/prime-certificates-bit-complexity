"""Integer budget tests for the distinct-index prime determinant route."""
from __future__ import annotations

from argparse import ArgumentParser
import json

if __package__:
    from .exact_race import window
else:
    from exact_race import window


def minimum_labels(b: int) -> int:
    if b < 2048:
        raise ValueError("requires b >= 2048")
    return (35 * b - 105) // 52 + 1


def bound(b: int, k: int = 16384, c: int = 0) -> dict:
    w = window(b, k, c)
    labels = minimum_labels(b)
    cap = w["continuation_limit"]
    lower = labels * b
    if 14**35 >= (5**35) * (2**52) or lower <= w["U"] + 2*b:
        raise ArithmeticError("exact determinant budget bound failed")
    return dict(bits=b, block=k, additive=c, labels_at_least=labels,
                full_writes_at_least=lower, U=w["U"], V=w["V"],
                continuation_limit=cap, excess_at_least=lower - cap,
                full_labels_affordable=cap // b, bits_per_label_at_most=cap // labels,
                selected_fixed_cap=b*b // 2, selected_rare_cap=11*b*b // 20)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=131072)
    parser.add_argument("--block", type=int, default=16384)
    parser.add_argument("--additive", type=int, default=0)
    args = parser.parse_args()
    print(json.dumps(bound(args.bits, args.block, args.additive), indent=2))
