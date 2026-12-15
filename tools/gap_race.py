"""Integer worksheet for the totient-gap criterion.

The explicit size formula applies at 2048 bits and above. The small
examples check the more general, exact product count instead.
"""
from __future__ import annotations

from argparse import ArgumentParser
from math import comb, gcd, isqrt
import json

if __package__:
    from .offset_relations import determinant
    from .fiber_race import reduced
else:
    from offset_relations import determinant
    from fiber_race import reduced


def bound(b: int) -> dict:
    if b < 2048:
        raise ValueError("explicit cutoff requires 2048 bits")
    r = b.bit_length()
    k = isqrt(b // (r+5)) - 1
    a = (b-1)//k
    if not (6 <= k and 32 <= a < b-1 and a*k < b <= (a+1)*k and
            (r+5)*(k+1) <= a and 12*a*k <= (1 << (r+4)) and r+4 <= a and
            b+r+(r+4)*k <= a*(k+1) and a*a < 2*b*(r+5)):
        raise ArithmeticError("rounding violated")
    old = reduced(b)["T_exponent"]
    return dict(bits=b, slots=k, prime_bits=a, prior_exponent=old, cutoff=f"2^{a}",
                exponent_saved=old-a, gap_slack_bits=a*(k+1)-b-r-(r+4)*k)


def primes_up_to(t: int):
    return [p for p in range(2, t+1) if all(p % i for i in range(2, isqrt(p)+1))]


def check(n: int, t: int, slots: int, xs: list[int], rows: list[tuple[int, ...]]) -> bool:
    """Small sufficient condition with explicit subproduct count.

    Checking t * C(pi(t),slots) > n*bits and t**slots < n is valid
    independently of the asymptotic parameter choice. The product must
    stay below n before reduction.
    """
    if not (1 < t < n and 0 < slots <= 64 and 1 <= len(rows) <= 256):
        return False
    if len(xs) != len(rows)+1 or t > len(xs) or xs[0] != 1:
        return False
    if not set(range(1, t+1)) <= set(xs):
        return False
    if t**slots >= n or t*comb(len(primes_up_to(t)), slots) <= n*n.bit_length():
        return False
    v = 1
    for y in xs:
        if y <= 0:
            return False
        v = v*y % n
    if gcd(v, n) != 1:
        return False
    for row in rows:
        if len(row) != 4 or min(row) < 0 or max(row) >= len(xs):
            return False
        a, b, c, d = row
        if (xs[a]*xs[b]-xs[c]*xs[d]) % n:
            return False
    d = abs(determinant(rows))
    return d != 0 and (n-1) % d == 0


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("bits", type=int, nargs="*", default=[2048, 4096, 131072])
    print(json.dumps([bound(b) for b in cli.parse_args().bits], indent=2))
