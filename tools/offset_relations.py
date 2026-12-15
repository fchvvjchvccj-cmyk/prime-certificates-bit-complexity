"""Exact affine rows and small factorization-free product certificates.

No determinant search here is a two-stack time guarantee. The square graph
covers an explicit interval, which is exponential in the bit length.
"""
from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
import json


def width(n: int) -> int:
    if n < 2:
        raise ValueError("expected n > 1")
    return 1 << ((n.bit_length() + 2) // 3)


def marked(n: int, word: int) -> int:
    w = width(n)
    d = 1 + 3 * n.bit_length() // 8
    if not 0 <= word < 1 << d:
        raise ValueError("wrong number of random bits")
    x = 8 * ((1 << d) + word) + 3
    return x << max(0, 2 * (w.bit_length() - 1) - (d + 3))


def four(h: int, d: int, r: int) -> tuple[int, int, int, int]:
    if not 0 < d <= h or abs(r) > h*h:
        raise ValueError("relation outside the proved bounds")
    k = 2*h // d + 1
    s = k*d + 1
    t = s - d
    q, c = divmod(-k*r, s)
    y = (1-k)*r - t*q
    for m in range(1, 6):
        row = c+(m+1)*s, y+m*t, c+m*s, y+(m+1)*t
        if len(set(row)) == 4:
            a, b, u, v = row
            if not (min(row) > 0 and max(row) <= 32*h
                    and a+b-u-v == d and a*b-u*v == r):
                raise ArithmeticError("invalid small row")
            return row
    raise ArithmeticError("all five choices blocked")


def independent(n: int, word: int, folded: bool = False) -> dict:
    w = width(n)
    if n.bit_length() < 2048:
        raise ValueError("the uniform construction starts at 2048 bits")
    y = marked(n, word)
    if folded:
        low = (8*word + 3) % w
        y = w*w + low
        d, r = divmod(n, w*w)
        r -= d*low
    else:
        d, r = divmod(n, y)
    pairs = four(2*w, 1, -y), four(2*w, d, r)
    for (a, b, u, v), err in zip(pairs, (0, n)):
        if (y+a)*(y+b) - (y+u)*(y+v) != err or y + max(a, b, u, v) >= n:
            raise ArithmeticError("wrong product difference")
    if r + d*y != n:
        raise ArithmeticError("directions not independent")
    return dict(center=y, rows=pairs, max_bits=max(max(row).bit_length() for row in pairs))


def relations(n: int, y: int, count: int):
    seen = {}
    for i, j in combinations(range(count), 2):
        residue = (y+i) * (y+j) % n
        for a, b in seen.setdefault(residue, []):
            if len({i, j, a, b}) == 4:
                yield i, j, a, b
        seen[residue].append((i, j))


def vector(m: int, row):
    v = [0]*m
    for k, i in enumerate(row):
        if i:
            v[i-1] += 1 if k < 2 else -1
    return v


def determinant(rows) -> int:
    """Fraction-free elimination with the reference column removed."""
    n = len(rows)
    mat = [vector(n, row) for row in rows]
    sign = prev = 1
    for j in range(n-1):
        if not mat[j][j]:
            k = next((k for k in range(j+1, n) if mat[k][j]), None)
            if k is None:
                return 0
            mat[j], mat[k] = mat[k], mat[j]
            sign = -sign
        d = mat[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                mat[i][k], rem = divmod(mat[i][k]*d - mat[i][j]*mat[j][k], prev)
                if rem:
                    raise ArithmeticError("nonintegral elimination")
        prev = d
    return sign*mat[-1][-1]


def verify(n: int, y: int, k: int, rows) -> bool:
    """Labels are the consecutive integers y through y + len(rows)."""
    if not (1 < n < k**3 and 2*k <= len(rows)+1 and y > 0) or isqrt(n)**2 == n:
        return False
    if len(rows) > 256:
        raise ValueError("explicit matrices restricted to small examples")
    prod = 1
    for i in range(len(rows) + 1):
        prod = prod * (y+i) % n
    if gcd(n, prod) != 1:
        return False
    for row in rows:
        if len(row) != 4 or min(row) < 0 or max(row) > len(rows):
            return False
        a, b, c, e = row
        if ((y+a)*(y+b)-(y+c)*(y+e)) % n:
            return False
    det = abs(determinant(rows))
    return det != 0 and (n-1) % det == 0


def select(m: int, rows):
    """Choose m independent integer rows. No field order is needed."""
    piv, out = {}, []
    for row in rows:
        v = vector(m, row)
        for i in range(m):
            if not v[i]:
                continue
            if i not in piv:
                piv[i] = v
                out.append(row)
                break
            a, b = piv[i][i], v[i]
            v = [a*x-b*y for x, y in zip(v, piv[i])]
            g = gcd(*v)
            if not g:
                break
            if g > 1:
                v = [x//g for x in v]
        if len(piv) == m:
            break
    return out


def search(n: int, word: int = 0):
    k = width(n)
    if k > 64:
        raise ValueError("small search only")
    y = marked(n, word)
    if isqrt(n)**2 == n or any(gcd(n, y+i) != 1 for i in range(2*k)):
        return None
    for count in (2*k, 3*k, 4*k):
        if y+count > n:
            continue
        edges = list(relations(n, y, count))
        if len(edges) < count-1:
            continue
        for candidates in (edges, reversed(edges)):
            rows = select(count-1, candidates)
            if len(rows) == count-1 and verify(n, y, k, rows):
                return rows
    return None


def scan():
    """Cross-check every odd input in the indicated interval using word zero."""
    stats, missed = Counter(), []
    for n in range(257, 2049, 2):
        prime = all(n % a for a in range(2, isqrt(n) + 1))
        rows = search(n)
        if rows and not prime:
            raise ArithmeticError(f"incorrect acceptance of {n}")
        if rows:
            stats[len(rows)] += 1
        elif prime:
            missed.append(n)
    return dict(tested=896, certified=sum(stats.values()), counts=dict(stats), missed=missed)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--scan", action="store_true", help="check all odd integers 257 through 2047")
    if cli.parse_args().scan:
        print(json.dumps(scan(), indent=2))
        raise SystemExit
    results = []
    for n in (257, 389, 561, 719, 983, 1009, 1021, 1105, 1729, 2027, 4007):
        rows = search(n)
        results.append(dict(n=n, center=marked(n, 0), k=width(n), found=rows is not None,
                            determinant=abs(determinant(rows)) if rows else None,
                            rows=len(rows) if rows else None))
    print(json.dumps(results, indent=2))
