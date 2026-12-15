"""Reference arithmetic for the reuse scan, with an explicit request log.

A modular-power request may have any base, so the trace records both
the base and the exponent. Counts are not two-stack running times.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
from typing import Callable, Iterable

if __package__:
    from .prefix_order import prefix
    from .short_order import small_prime
else:
    from prefix_order import prefix
    from short_order import small_prime


@dataclass
class Log:
    yes: bool = False
    powers: list[tuple[int,int]] = field(default_factory=list)
    certify: list[int] = field(default_factory=list)
    products: int = 0
    reused: list[int] = field(default_factory=list)
    reason: str = "invalid"


def reuse(n: int, a: int, factors: Iterable[int], auth: Callable[[int],bool] = small_prime) -> Log:
    r = Log()
    if not 0 < a < n:
        return r
    e,f,c,seen = n-1,1,1,False
    cut = (n.bit_length()+1)//2
    source = iter(factors)
    while True:
        if c == 0:
            r.reason = "zero"
            return r
        if f.bit_length() > cut:
            r.yes = seen
            r.reason = "retained" if seen else "unknown"
            return r
        if e.bit_length() <= cut:
            r.reason = "short"
            return r
        q = next(source,None)
        if q is None or q < 2 or e % q or e//q % f:
            return r
        if f % q == 0:
            r.reused.append(q)
            f *= q
            continue
        r.powers.append((a,e//q))
        v = pow(a,e//q,n)
        if v == 1:
            e //= q
            seen = True
            continue
        if q == 2:
            if not seen and v != n-1:
                r.reason = "sign"
                return r
        else:
            r.certify.append(q)
            if not auth(q):
                r.reason = "factor"
                return r
            if not seen:
                r.powers.append((v,q))
                if pow(v,q,n) != 1:
                    r.reason = "lift"
                    return r
        seen = True
        f *= q
        c = c*(v+n-1) % n
        r.products += 1


def compare(n: int, a: int, factors: list[int]) -> dict:
    old = prefix(n,a,factors)
    new = reuse(n,a,factors)
    if old.yes and not new.yes:
        raise ArithmeticError("lost an old acceptance")
    if 2 in new.certify or len(set(new.certify)) != len(new.certify):
        raise ArithmeticError("duplicate or dyadic authentication")
    if len(new.powers) > len(factors)+1:
        raise ArithmeticError("power request budget exceeded")
    return dict(n=n,base=a,factors=factors,original=asdict(old),reuse=asdict(new))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int)
    cli.add_argument("base",type=int)
    cli.add_argument("factors",type=int,nargs="*")
    args = cli.parse_args()
    print(json.dumps(compare(args.n,args.base,args.factors),indent=2))
