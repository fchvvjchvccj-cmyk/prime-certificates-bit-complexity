"""Finite reference data for the shared, determinant-free verifier.

The finite test uses the exact binomial condition in Fourth.global_order.
The demonstration generator enumerates an orbit to obtain test positions.
It is not an implementation at the asymptotic cost target.
"""
from __future__ import annotations

from argparse import ArgumentParser
from math import gcd
import json

if __package__:
    from .fourth_race import ratio_size
    from .gap_race import primes_up_to
    from .relation_graph import factors
else:
    from fourth_race import ratio_size
    from gap_race import primes_up_to
    from relation_graph import factors


def footprint(b: int) -> dict:
    if b < 131072:
        raise ValueError("uniform bound starts at 131072 bits")
    h, r = b*b//12, b.bit_length()
    lo = (h + h.bit_length()-1)//h.bit_length()-1
    hi = 2*b + 2*h//r
    if not 8*b <= lo <= hi or r * (6 + (hi+b+1)*5*(b+1)) > b**3:
        raise ArithmeticError("cardinality inequality failed")
    return dict(bits=b, seed_ceiling=h, seed_count_lower=lo, seed_count_upper=hi,
                rows_upper=b**3//r, full_index_writes_lower=b*lo,
                rare_branch_max_bits_per_seed=(11*b*b//20)//lo)


def diagram(n: int, f: int, places: dict[int, int]):
    goals = {n-1, *places.values(), *((n-1)//r for r in factors(f))}
    pool = {1, 2, 3, 4, 5}
    for y in goals:
        for d in range(n.bit_length()+1):
            j = y >> d
            pool.update(range(max(0, j-2), j+3))
    rows = [(1, 4, 5)]
    for t in sorted(pool):
        if t >= 3:
            a = (t-1)//2
            rows.append((a, t-a, t))
    return pool, rows


def check(n: int, f: int, h: int, k: int, places: dict[int, int], values: dict[int, int]) -> bool:
    if not (1 < n <= 100000 and 1 <= f < n <= f**4) or (n-1) % f:
        return False
    if not ratio_size(n, h, k) or set(places) != set(primes_up_to(h)):
        return False
    if any(not 0 < j < n for j in places.values()):
        return False
    pool, rows = diagram(n, f, places)
    if values.keys() != pool or any(x < 0 for x in values.values()):
        return False
    if values[n-1] != 1 or any(values[j] != t for t, j in places.items()):
        return False
    acc = values[3] % n
    for r in factors(f):
        acc = acc * max(0, values[(n-1)//r]-1) % n
    if gcd(n, acc) != 1:
        return False
    return all((values[a]*values[b] - values[t]) % n == 0 for a, b, t in rows)


def toy(n: int, f: int, h: int, g: int):
    if not 2 <= n <= 100000 or not 1 < g < n or not 1 <= h < n:
        raise ValueError("small reference orbit required")
    xs, where, value = {0: 1}, {}, 1
    for j in range(1, n+2):
        value = value*g % n
        where.setdefault(value, j)
        xs[j] = value
    if len(where) != n-1:
        raise ValueError("fixture requires a full orbit")
    places = {p: where[p] for p in primes_up_to(h)}
    pool, rows = diagram(n, f, places)
    return places, {j: xs[j] for j in pool}, rows


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=131072)
    example, values, rows = toy(97, 4, 9, 5)
    print(json.dumps(dict(footprint=footprint(cli.parse_args().bits),
                          sample=dict(n=97, F=4, places=example, rows=len(rows),
                                      verified=check(97, 4, 9, 1, example, values))), indent=2))
