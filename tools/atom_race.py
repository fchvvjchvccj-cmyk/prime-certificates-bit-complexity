"""Tiny examples of adaptive coprime ratios on a product graph.

No table of logarithms is built. The initial terminal and projection
rows still have ordinary exponentiation cost in this reference search.
"""
from __future__ import annotations
from math import comb, gcd
from itertools import combinations_with_replacement
import json
if __package__:
    from .relation_graph import factors
else:
    from relation_graph import factors


def enough(n, h, k, count):
    if not (1 < n and 2 <= h and 0 < 2*k <= count):
        return False
    return h**(2*k) < n < (comb(count, k)*comb(count-k, k))**2


def quota(bits, k):
    if bits < 131072 or k < 1:
        raise ValueError("use the exact finite test on small inputs")
    return 2*k-1+((k+1)*(3*bits//10)+1)//2


def slots(n, h):
    if n < 2 or h < 2:
        raise ValueError("invalid parameters")
    # Binary search for the logarithm to base H, rounded down.
    lo, hi = 0, n.bit_length()
    while lo+1 < hi:
        mid = (lo+hi)//2
        if h**mid < n:
            lo = mid
        else:
            hi = mid
    return lo//2


def profile(bits):
    h = bits*bits//12
    lo, hi = slots(1 << (bits-1), h), slots((1 << bits)-1, h)
    return dict(bits=bits, ceiling=h, min_slots=lo, max_slots=hi,
                min_quota=quota(bits, lo), max_quota=quota(bits, hi),
                guaranteed_pool_lower=(h+h.bit_length()-1)//h.bit_length()-1)


def access(n, h, values):
    """Compare stored values by small multiples. No modular inverses."""
    idx = {y: t for t, y in values.items()}
    used, out = 1, {}
    for a in range(2, h+1):
        if gcd(used, a) != 1:
            continue
        for j, y in values.items():
            i = idx.get(a*y % n)
            if i is not None:
                out[a] = (i, j)
                used *= a
                break
    return out


def verify(n, f, h, k, values, parent, links):
    if not (1 < n <= 100000 and 1 < f < n <= f**4 and (n-1) % f == 0):
        return False
    if not enough(n, h, k, len(links)) or values.get(0) != 1 or values.get(n-1) != 1:
        return False
    if any(not 0 <= i < n or not 0 <= y < n for i, y in values.items()):
        return False
    for i, value in values.items():
        if i >= 2:
            a = parent.get(i, 0)
            if not (0 < a < i and a in values and i-a in values):
                return False
            if values[a]*values[i-a] % n != value:
                return False
    for r in factors(f):
        t = (n-1)//r
        if t not in values or gcd(n, values[t]-1) != 1:
            return False
    used = 1
    for a, (i, j) in links.items():
        if not (1 < a <= h and gcd(used, a) == 1 and i in values and j in values):
            return False
        if values[i] != a*values[j] % n:
            return False
        used *= a
    return True


def attempt(n, f, h, k, base, extra=4):
    if not (2 < n <= 4096 and 1 < f < n and (n-1) % f == 0 and 1 < h <= 128
            and 1 < base < n and 0 <= extra <= 16):
        raise ValueError("small reference search only")
    values = {0: 1, 1: base}
    parent = {}

    def insert(t):
        if t in values:
            return
        a = t//2
        insert(a)
        insert(t-a)
        parent[t] = a
        values[t] = values[a]*values[t-a] % n

    insert(n-1)
    if values[n-1] != 1:
        return None
    for r in factors(f):
        t = (n-1)//r
        insert(t)
        if gcd(n, values[t]-1) != 1:
            return None

    for i in range(extra+1):
        got = access(n, h, values)
        if verify(n, f, h, k, values, parent, got):
            return dict(base=base, values=values, parent=parent, links=got,
                        rows=len(parent), extra=i)
        if i == extra:
            break
        best = None
        for a, b in combinations_with_replacement(sorted(values), 2):
            if a+b >= n-1 or a+b in values:
                continue
            v = values[a]*values[b] % n
            if v in values.values():
                continue
            count = len(access(n, h, {**values, a+b: v}))
            if best is None or count > best[0]:
                best = (count, a, b, v)
        if best is None:
            return None
        _, a, b, v = best
        values[a+b], parent[a+b] = v, a
    return None


def search(n, f, h, k):
    best = None
    for g in range(2, min(n, 21)):
        result = attempt(n, f, h, k, g)
        if result and (not best or result["rows"] < best["rows"]):
            best = result
    return best


if __name__ == "__main__":
    print(json.dumps(profile(131072)))
    for args in ((97, 4, 9, 1), (193, 4, 13, 1), (257, 8, 15, 1), (1009, 6, 31, 1)):
        info = search(*args)
        print(json.dumps(dict(n=args[0], result=info)))
