"""Small fourth-root graphs, using exact finite ratio counts.

The toy builder discovers exponents by a complete orbit, which is
not a proposed large-input solver. Both checks use local products.
"""
from __future__ import annotations
from math import gcd
import json
if __package__:
    from .fourth_race import ratio_size
    from .gap_race import primes_up_to
    from .offset_relations import determinant
    from .relation_graph import factors
else:
    from fourth_race import ratio_size
    from gap_race import primes_up_to
    from offset_relations import determinant
    from relation_graph import factors


def column(rows, pivot: int) -> list[int]:
    if not 0 <= pivot < len(rows):
        raise ValueError("invalid row")
    out = [0]
    for i in range(1, len(rows)+1):
        temp = list(rows)
        temp[pivot] = (i, 0, 0, 0)
        out.append(determinant(temp))
    return out


def check(n: int, f: int, h: int, slots: int, labels: list[int], rows,
          root: int, *, pivot: int | None = None, coords: list[int] | None = None) -> bool:
    m = len(rows)
    if not 1 <= m <= 160 or not 1 <= root <= m or len(labels) != m+1:
        return False
    if not ratio_size(n, h, slots) or not 1 < f < n <= f**4 or labels[0] != 1:
        return False
    if not set(primes_up_to(h)) <= set(labels[1:]):
        return False
    if any(x < 1 or x >= n for x in labels):
        return False
    acc = 1
    for x in labels:
        acc = acc*x % n
    if gcd(acc, n) != 1:
        return False
    for row in rows:
        if len(row) != 4 or min(row) < 0 or max(row) > m:
            return False
        a, b, c, d = row
        if (labels[a]*labels[b] - labels[c]*labels[d]) % n:
            return False
    order = abs(determinant(rows))
    if not order or order % f or (n-1) % order:
        return False
    if coords is None:
        if pivot is None or not 0 <= pivot < m:
            return False
        v = column(rows, pivot)
        if gcd(v[root], order) != 1:
            return False
    else:
        if pivot is not None or len(coords) != len(labels) or coords[0] != 0 or coords[root] != 1:
            return False
        if any(not 0 <= a < order for a in coords):
            return False
        if any((coords[a]+coords[b]-coords[c]-coords[d]) % order for a, b, c, d in rows):
            return False
        v = coords
    return all(any(v[i] % (order//p) == 0 and gcd(n, labels[i]-1) == 1
                   for i in range(1, m+1)) for p in factors(f))


def toy(n: int = 97, g: int = 5, f: int = 4, h: int = 9):
    if not 3 <= n <= 4096 or not 1 <= g < n or not 1 < f < n or not 1 <= h < n:
        raise ValueError("tiny orbits only")
    orbit, v = {}, 1
    while v not in orbit:
        orbit[v] = len(orbit)
        v = v*g % n
    if v != 1 or len(orbit) != n-1:
        raise ValueError("fixture requires a full orbit")
    order = n-1
    need = {order, 1, *(orbit[p] for p in primes_up_to(h)), *(order//p for p in factors(f))}
    work = list(need)
    while work:
        t = work.pop()
        if t > 1:
            for a in (t//2, t-t//2):
                if a not in need:
                    need.add(a)
                    work.append(a)
    coords = [0] + sorted(need - {order})
    idx = {v: i for i, v in enumerate(coords)}
    idx[order] = 0
    values = list(orbit)
    labels = [values[a] for a in coords]
    rows = [(idx[t//2], idx[t-t//2], idx[t], 0) for t in sorted(need) if t > 1]
    return labels, rows, coords


if __name__ == "__main__":
    x, rows, coords = toy()
    args = 97, 4, 9, 1, x, rows, 1
    print(json.dumps(dict(n=97, F=4, labels=x, rows=rows, determinant=determinant(rows),
                          coordinates=coords, adjugate_column=column(rows, len(rows)-1),
                          by_column=check(*args, pivot=len(rows)-1),
                          by_coordinates=check(*args, coords=coords))))
