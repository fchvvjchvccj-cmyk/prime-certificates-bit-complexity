"""Check two-test costs at one input. Times exclude the fork and halt.
This does not establish correctness of a trace, a label, or a primality test."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json

if __package__:
    from .bit_race_costs import costs
else:
    from bit_race_costs import costs


def compare(bits: int, prefix: int, left: int, right: int, resumed: int,
            verdicts: str) -> dict:
    """W (resumed) is an explicit measured or proved cost, never a free reset."""
    if type(bits) is not int or bits < 65:
        raise ValueError("expected at least 65 bits")
    if any(type(x) is not int or x < 0 for x in (prefix, left, right, resumed)):
        raise ValueError("all segment lengths must be nonnegative integers")
    if verdicts not in ("00", "01", "10", "11"):
        raise ValueError("expected two acceptance flags (left then right)")
    u, v, _ = costs(bits)
    gap = u - v
    wins = verdicts.count("1")
    first = verdicts[0] == "1"
    probes = [prefix + left + 3, prefix + right + 3]
    peak = max(probes)
    # Accepted one-bit certificates need one end test for each tape, plus halt.
    if any(flag == "1" and t < bits + 4 for flag, t in zip(verdicts, probes)):
        raise ValueError("an accepting verifier path is below its read lower bound")
    cost = prefix + left + (0 if first else resumed) + 2
    if wins and cost < bits + 3:
        raise ValueError("a successful generator is below its read lower bound")
    baseline = Fraction(sum(probes), wins) if wins else None
    slack = v - 1 - peak
    extra = left + resumed - max(left, right)
    # Algebraic equality holds in signed arithmetic even if E fails.
    if not first and u - 1 - cost != gap + 1 + slack - extra:
        raise ArithmeticError("exact remaining budget disagrees with total")
    return dict(bits=bits, U=u, V=v, gap=gap, flags=verdicts,
                verifier_probes_00_10=probes, E=peak < v, verifier_slack=slack,
                generator_steps=cost, successful_certificate=("0" if first else "1") if wins else None,
                F=cost < u if wins else None, generator_slack=u - 1 - cost if wins else None,
                max_resumed_steps=u - 3 - prefix - left if verdicts == "01" else None,
                extra_over_longer_branch=extra if verdicts == "01" else None,
                original_success_mass=str(Fraction(wins, 2)), new_success_mass=int(wins > 0),
                original_expected=str(baseline) if wins else None,
                original_F=baseline < u if wins else None,
                saved=str(baseline - cost) if wins else None)


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("bits", "prefix", "left", "right", "resumed"):
        cli.add_argument(arg, type=int)
    cli.add_argument("verdicts", choices=["00", "01", "10", "11"],
                     help="two test outcomes, not the certificate itself")
    args = cli.parse_args()
    try:
        result = compare(**vars(args))
    except ValueError as error:
        cli.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
