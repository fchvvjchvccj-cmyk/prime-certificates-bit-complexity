"""Integer checks for the full prefix; no continuation is assumed to exist."""
from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
import json

if __package__:
    from .frame_guard import high, whole
    from .bit_race_costs import costs
    from .short_order import small_prime
else:
    from frame_guard import high, whole
    from bit_race_costs import costs
    from short_order import small_prime


def dispatch(n: int, cutoff: int, b: tuple[int,...] = (0,1)):
    """Emulate the bounded table for small inputs only, charging before halt."""
    if n < 0 or not 1 <= cutoff <= 20:
        raise ValueError("finite emulator needs a positive cutoff at most 20")
    a = deque(high(n))
    l = deque(b)
    l.appendleft(0)
    total = 1
    history,large,last = [],False,None
    while a:
        bit = a.popleft()
        last = bit
        if not large:
            history.insert(0,bit)
            if len(history) == cutoff:
                history.clear()
                large = True
        l.appendleft(bit)
        l.appendleft(1)
        total += 3
    total += 1
    if not large:
        value = sum(bit << i for i,bit in enumerate(history))
        return "small", small_prime(value), total
    if not last:
        return "even",False,total
    while l.popleft():
        a.appendleft(l.popleft())
        total += 3
    total += 1
    if list(a) != high(n) or tuple(l) != b:
        raise ArithmeticError("stack restoration failed")
    return "large odd",None,total


def bounds(bits: int, k: int = 16384, q: int = 69) -> dict:
    if k < 16384 or q < 2 or 236*q > k or bits < 8*k:
        raise ValueError("expected b >= 8K, K >= max(16384,236Q), Q >= 2")
    result = whole(bits,k)
    through = result["through_guard"]+6*bits+3
    u,v,_ = costs(bits)
    if q*through > bits*bits:
        raise ArithmeticError("share too small")
    slope = Fraction(2,3) - Fraction(1,q)
    budget = slope*bits*bits
    floor = budget.numerator//budget.denominator
    if through+floor >= v:
        raise ArithmeticError("strict verifier target missed")
    result.update(Q=q,dispatch=6*bits+3,through_with_dispatch=through,
                  share_ceiling=bits*bits//q,sufficient_slope=str(slope),
                  sufficient_steps=floor,U=u,V=v,
                  conditional_verifier_slack=v-through-floor)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits",type=int,default=131072)
    parser.add_argument("--block",type=int,default=16384)
    parser.add_argument("--q",type=int,default=69)
    args = parser.parse_args()
    print(json.dumps(bounds(args.bits,args.block,args.q),indent=2))
