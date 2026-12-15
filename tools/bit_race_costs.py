"""Exact CM thresholds for a proposed pair. This calculator checks numbers, not programs."""

import argparse
from fractions import Fraction


def costs(bits: int) -> tuple[int, int, list[int]]:
    """Return CM.U, CM.V and the canonical path without the starting node."""
    if bits < 0:
        raise ValueError("negative bit length")
    u, v, path = 0, 0, []
    while bits > 64:
        child = bits // 2 + 2
        u += bits * child
        v += bits * (child - 1)
        path.append(child)
        bits = child
    return u, v, path


def generation_passes(u: int, attempt: Fraction, success: Fraction) -> bool:
    """The attempt cost already includes weighted failures."""
    if attempt < 0 or not 0 < success <= 1:
        raise ValueError("expected nonnegative attempt cost and 0 < success <= 1")
    return attempt < u * success


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("bits", type=int, nargs="+", help="bit lengths at least 65")
    cli.add_argument("--attempt", type=Fraction, help="mean cost per attempt over all leaves")
    cli.add_argument("--success", type=Fraction, help="success probability, e.g. 1/4")
    cli.add_argument("--verify", type=int, help="worst verifier fuel, including halt")
    cli.add_argument("--trace", type=int, help="one-bit controller time after skip removal")
    args = cli.parse_args()
    if min(args.bits) < 65:
        cli.error("use bit lengths >= 65")
    if (args.attempt is None) != (args.success is None):
        cli.error("provide --attempt and --success together")
    if any(x is not None and x < 0 for x in (args.verify, args.trace)):
        cli.error("times must be nonnegative")
    for b in args.bits:
        u, v, path = costs(b)
        print(f"b={b}  U={u}  V={v}  path={path}")
        print(f"  max verifier={v-1}  max accepted length={v-b-4}  max one-bit time={v-3}")
        if args.verify is not None:
            print(f"  E: {args.verify} < {v} = {args.verify < v}")
        if args.attempt is not None:
            try:
                passed = generation_passes(u, args.attempt, args.success)
            except ValueError as err:
                cli.error(str(err))
            print(f"  F: {args.attempt} < {u * args.success} = {passed}")
        if args.trace is not None:
            print(f"  one-bit: {args.trace} + 2 < {v} = {args.trace + 2 < v}")


if __name__ == "__main__":
    main()
