"""Exact costs for a single finite binary choice tree (conditional on its supplied times)."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from typing import Iterable

if __package__:
    from .bit_race_costs import costs
else:
    from bit_race_costs import costs


@dataclass(frozen=True)
class Leaf:
    word: str
    time: int  # core including halt, before copying choices or checking the end
    accept: bool


def gap_data(bits: int) -> dict[str, int]:
    u, v, path = costs(bits)
    nodes = [bits, *path]
    d = sum(nodes[:-1])
    parity = sum(s % 2 for s in nodes[:-1])
    if d != u - v or d + 2 * nodes[-1] + parity != 2 * bits + 4 * len(path):
        raise ArithmeticError("CM gap identity failed")
    return dict(U=u, V=v, gap=d, terminal=nodes[-1], height=len(path), odd_parents=parity)


def _tree(bits: int, leaves: Iterable[Leaf]) -> list[Leaf]:
    items = list(leaves)
    limit = 8 * (3 + bits * (6 * (bits + 2) + 20))
    for a in items:
        if not isinstance(a.word, str) or set(a.word) - {"0", "1"}:
            raise ValueError("a choice word is a string of bits")
        if type(a.time) is not int or a.time < len(a.word) + 1:
            raise ValueError("core time must pay for all choices and the halt")
        if type(a.accept) is not bool:
            raise ValueError("accept must be a Boolean")
        if a.accept and not 0 < len(a.word) <= limit:
            raise ValueError("successful certificate is empty or over budget")
        if a.accept and a.time < bits + len(a.word) + 2:
            raise ValueError("accepted core time violates the two-tape read lower bound")
    items.sort(key=lambda a: a.word)
    if any(y.word.startswith(x.word) for x, y in zip(items, items[1:])):
        raise ValueError("duplicate or prefix-related leaves")
    if sum(Fraction(1, 1 << len(a.word)) for a in items) != 1:
        raise ValueError("incomplete finite tree")
    return items


def screen(bits: int, leaves: Iterable[Leaf], *, prime: bool = True) -> dict:
    """Check a supplied profile, not primality, uniformity or realizability."""
    if type(bits) is not int or bits < 65:
        raise ValueError("the bit race starts at 65 bits")
    items = _tree(bits, leaves)
    result = gap_data(bits)
    u, v, gap = result["U"], result["V"], result["gap"]
    mass = total = failed = printed = slack = Fraction(0)
    peak = 0
    for a in items:
        w = Fraction(1, 1 << len(a.word))
        g, verify = a.time + len(a.word), a.time + 1
        total += w * g
        peak = max(peak, verify)
        if a.accept:
            mass += w
            printed += w * len(a.word)
            slack += w * (v - verify)
        else:
            failed += w * g
    if prime != bool(mass):
        raise ValueError("declared prime status disagrees with the existence of success")
    credit = u * mass - total
    if credit != (gap + 1) * mass + slack - printed - failed:
        raise ArithmeticError("inconsistent replay accounting")
    result.update(success_mass=str(mass), attempt=str(total), failure_work=str(failed),
                  success_writes=str(printed), verifier_slack_on_success=str(slack),
                  expected=str(total / mass) if mass else None,
                  credit=str(credit) if prime else None, verifier_peak=peak,
                  E=peak < v, F=credit > 0 if prime else None)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path, help="JSON with bits, prime and leaves")
    args = parser.parse_args()
    try:
        doc = json.loads(args.profile.read_text(encoding="utf-8-sig"))
        if type(doc["prime"]) is not bool:
            raise ValueError("prime must be a Boolean")
        result = screen(doc["bits"], [Leaf(**a) for a in doc["leaves"]], prime=doc["prime"])
    except (OSError, ValueError, KeyError, TypeError) as err:
        parser.error(str(err))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
