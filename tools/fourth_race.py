"""Finite checks of a fourth-root local constraint and a global order.

The order scan and factorization here are independent small-input
oracles. They are not subroutines of a deadline-compliant machine.
"""
from __future__ import annotations

from math import comb, gcd
from argparse import ArgumentParser
import json
if __package__:
    from .relation_graph import factors, network, orbit
    from .gap_race import primes_up_to
else:
    from relation_graph import factors, network, orbit
    from gap_race import primes_up_to


def parameters(bits: int) -> dict:
    if bits < 131072:
        raise ValueError("uniform ratio bound requires 131072 bits")
    h = bits*bits // 12
    if h.bit_length() < 30 or 40*h.bit_length()**2 >= bits:
        raise ArithmeticError("bad width")
    bound = 12 + 5*(bits+1)**2 + 5*(h+1)*(bits+1)
    return dict(bits=bits, prime_seed_ceiling=h,
                fourth_root_sufficient_power_of_two=(bits+3)//4,
                structural_rows_at_most=bound, coarse_cubic_bound=bits**3)


def ratio_size(n: int, h: int, k: int) -> bool:
    if not 1 < n or not 1 <= h <= 100000 or not 1 <= k <= 128:
        return False
    p = len(primes_up_to(h))
    return 2*k <= p and h**(2*k) < n < (comb(p, k)*comb(p-k, k))**2


def local(n: int, f: int, lab: dict[int, int]) -> bool:
    """Partial-order diagram, requiring only the fourth-root threshold."""
    if not 3 <= f < n <= f**4:
        return False
    pool, edges = network(f)
    if lab.keys() != pool or any(not 0 <= a < n for a in lab.values()):
        return False
    if lab[0] != 1 or lab[f] != 1:
        return False
    if any(lab[a]*lab[b] % n != lab[c] for a, b, c in edges):
        return False
    w = 1
    for p in factors(f):
        w = w*max(0, lab[f//p]-1) % n
    return gcd(w, n) == 1


def oracle(n: int, x: int, f: int) -> tuple[bool, bool]:
    """Evaluate the two mathematical premises without assuming primality."""
    if not 2 <= n <= 100000 or gcd(x, n) != 1 or f <= 0:
        raise ValueError("small unit and positive common factor required")
    d, _ = orbit(n, x)
    return (n-1) % d == 0 and n < d*d, n <= f**4 and all((p-1) % f == 0 for p in factors(n))


def example():
    n, f = 1009, 6
    for y in range(1, n):
        order, lab = orbit(n, y)
        if order == f and local(n, f, lab):
            break
    for x in range(2, n):
        if orbit(n, x)[0] == n-1:
            break
    return dict(n=n, local_factor=f, local_label=y, global_label=x,
                global_order=orbit(n, x)[0], prime_seed_ceiling=31, slots=1,
                finite_ratio_bound=ratio_size(n, 31, 1),
                global_and_local=oracle(n, x, f))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=131072)
    print(json.dumps([parameters(cli.parse_args().bits), example()], indent=2))
