"""Integer thresholds and small witnesses for the short-seed test.

Use exponent inequalities at real bit widths. For tiny moduli the
demonstration instantiates the parameterized theorem, not its 2048-bit
specialization. No timings are inferred from Python operations.
"""
from __future__ import annotations

from argparse import ArgumentParser
from math import gcd, isqrt
import json

if __package__:
    from .offset_relations import determinant
else:
    from offset_relations import determinant


def profile(bits: int) -> dict:
    if bits < 2048:
        raise ValueError("explicit thresholds start at 2048 bits")
    r = bits.bit_length()
    a = 2 * (bits + 2 * r + 3) // 7 + 1
    j = bits + 2 * r - 3 * a
    s = 1 << r
    slack = (s - 1) * a - 2 * s * (j + 3)
    if not (0 <= j and 2 * r < a < bits - 1 and slack >= 0):
        raise ArithmeticError("seed proof precondition failed")
    old = (bits + 2) // 3 + 1
    return dict(bits=bits, s=s, T_exponent=a, J_exponent=j, span_slack=slack,
                previous_interval_exponent=old, exponent_saved=old-a)


def admissible(n: int, t: int, j: int, s: int) -> bool:
    """Small direct form of the four numerical conditions."""
    if not (1 < n and 2 <= t and 1 <= j and 1 <= s <= 256):
        return False
    return s*s < t and (3*(j+1))**(2*s) <= t**(s-1) and s*s*n < t**3*j


def check(n: int, t: int, j: int, s: int, xs: list[int], rows: list[tuple[int, ...]],
          replace: int, column: int) -> bool:
    """Special case of the Lean pivot test with a coordinate replacement."""
    if not admissible(n, t, j, s) or isqrt(n)**2 == n:
        return False
    m = len(rows)
    if not (1 <= m <= 256 and len(xs) == m+1 and 0 <= replace < m and 1 <= column <= m):
        return False
    if xs[0] != 1 or t > m+1 or not set(range(1, t+1)) <= set(xs):
        return False
    value = 1
    for x in xs:
        if not 1 <= x < n:
            return False
        value = value*x % n
    if gcd(value, n) != 1:
        return False
    for row in rows:
        if len(row) != 4 or min(row) < 0 or max(row) > m:
            return False
        a, b, c, e = row
        if (xs[a]*xs[b] - xs[c]*xs[e]) % n:
            return False
    d = abs(determinant(rows))
    if not d or (n-1) % d:
        return False
    alternative = rows.copy()
    alternative[replace] = (column, 0, 0, 0)
    return gcd(d, determinant(alternative)) == 1


def cycle(n: int, base: int):
    """Test fixture only. Materializing all residues costs exponential time."""
    if not 3 <= n <= 258 or not 2 <= base < n:
        raise ValueError("small demonstration only")
    xs, v = [1], base
    for _ in range(n-2):
        xs.append(v)
        v = v * base % n
    rows = [(1, i, (i+1) % (n-1), 0) for i in range(1, n-1)]
    return xs, rows


def smooth(x: int, t: int) -> bool:
    if x < 1 or t < 1:
        raise ValueError("positive arguments required")
    for i in range(2, t+1):
        while x % i == 0:
            x //= i
    return x == 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="*", type=int, default=[2048, 4096, 131072])
    print(json.dumps([profile(b) for b in parser.parse_args().bits], indent=2))
