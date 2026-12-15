"""Exact numerical checks for the single-word projection route. No primality oracle.

Input --prime and --order are intended to satisfy the stated prime/order
assumptions. Source size tests cannot establish those assumptions.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import isqrt
import json

if __package__:
    from .bit_race_costs import costs
else:
    from bit_race_costs import costs


def widths(bits: int, k: int) -> dict[str, int]:
    if bits < 256 or not 2 <= k <= 6:
        raise ValueError("expected b >= 256 and 2 <= k <= 6")
    z = (bits + 4*k - 1) // (4*k)
    j = (k + 2) * z
    d = (bits - j + 8 + 4 * bits.bit_length() + 1) // 2
    # Original affine sampler parameters. Its separate threshold is essential.
    s = 3 * ((bits.bit_length() + 1) // 2)
    old = 2 * (s + 8*k*(2*s))
    return dict(bits=bits, k=k, scale=z, min_order_exponent=j,
                random_bits=d, base_bits=d+1, old_formal_span=old,
                old_sufficient_start=1 << (4*k.bit_length() + 40))


def profile(p: int, q: int, k: int, overhead: int = 0) -> dict:
    if q < 2 or p <= 2 or (p-1) % q or overhead < 0:
        raise ValueError("expected q >= 2 dividing p-1 and a nonnegative additive error")
    b, u = p.bit_length(), (p-1)//q
    row = widths(b, k)
    if q < 1 << row["min_order_exponent"]:
        raise ValueError("q is below the Source threshold")
    d = row["random_bits"]
    n = 1 << d
    if not ((2*n)**2 <= p and 256*b**4*u < n*n and 2*d <= b):
        raise ArithmeticError("invalid ratio parameters")
    # k0*bad^2 <= u*k0^2+(2*N)^2, k0 = 32*b^2.
    k0 = 32*b*b
    bad = isqrt((u*k0*k0 + (2*n)**2)//k0)
    risk = Fraction(bad, n)
    if not 2*b*risk < 1:
        raise ArithmeticError("failed to obtain required probability")
    U, V, _ = costs(b)
    # The verifier pays one more step than the core, the generator writes d bits.
    ceiling = Fraction(V + overhead - 1 + d, 1 - risk)
    row.update(cofactor_bits=u.bit_length(), basic_word_bits=(2*b*u).bit_length(),
               threshold_for_transfer=256 + 2*overhead, failure_upper=str(risk),
               uniform_failure_bound=f"< 1/{2*b}", U=U, V=V,
               conditional_expected_upper=str(ceiling),
               conditional_F=ceiling < U, large_enough=b >= 256 + 2*overhead)
    return row


def project(p: int, q: int, k: int, word: int) -> tuple[int, int]:
    d = profile(p, q, k)["random_bits"]
    if not 0 <= word < (1 << d):
        raise ValueError("word out of range")
    a = (1 << d) + word
    return a, pow(a, (p-1)//q, p)


def hit(factor: int, u: int, j: int = 0) -> bool:
    """Match the verifier's discriminant test including sign and parity."""
    if min(factor, u) <= 0 or j < 0:
        raise ValueError("bad discriminant parameters")
    quotient, rem = divmod(u-1, factor)
    if j >= quotient:
        return False
    total = rem + 1 + factor*j
    disc = total**2 - 4*(quotient-j)
    if disc < 0:
        return False
    root = isqrt(disc)
    return root*root == disc and (root-total) % 2 == 0


def verify_known_q(n: int, q: int, y: int) -> bool:
    """For previously certified prime q only. No acceptance outside the cubic range."""
    if q < 2 or not 1 < y < n or (n-1) % q or pow(y, q, n) != 1:
        return False
    return n < (q+1)**2 or (n < q**3 and not hit(q, (n-1)//q))


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=2048)
    cli.add_argument("--k", type=int, choices=range(2, 7))
    cli.add_argument("--prime", type=int)
    cli.add_argument("--order", type=int)
    cli.add_argument("--overhead", type=int, default=0)
    args = cli.parse_args()
    try:
        if args.prime is None and args.order is None:
            result = [widths(args.bits, k) for k in ([args.k] if args.k else range(2,7))]
        elif args.prime is not None and args.order is not None and args.k:
            result = profile(args.prime, args.order, args.k, args.overhead)
        else:
            cli.error("for a profile provide --prime, --order and --k together")
    except ValueError as error:
        cli.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
