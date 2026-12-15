"""Tiny exact tests of local product certificates, not a timing model.

The reference generator uses a deliberately slow orbit to find the order.
Both verifiers avoid large modular powers. A second, independent search
finds small cyclic diagrams using only residues and local products.
"""
from __future__ import annotations

from collections.abc import Sequence
from itertools import combinations
from math import gcd, isqrt
import json


def trial_prime(n: int) -> bool:
    if n > 10**8:
        raise ValueError("small determinant authentication only")
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def factors(n: int) -> list[int]:
    if not 1 <= n <= 10**8:
        raise ValueError("reference factorization outside range")
    out = []
    i = 2
    while i * i <= n:
        if n % i == 0:
            out.append(i)
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        out.append(n)
    return out


def network(order: int) -> tuple[set[int], list[tuple[int, int, int]]]:
    b = order.bit_length()
    pool = set(range(1, 6))
    for t in [order] + [order // r for r in factors(order)]:
        for level in range(b + 1):
            c = t >> level
            pool.update(range(max(0, c - 2), c + 3))
    edges = [(1, 4, 5)]
    for c in sorted(pool):
        if c >= 3:
            a = (c - 1) // 2
            edges.append((a, c - a, c))
    return pool, edges


def verify(n: int, order: int, labels: dict[int, int]) -> bool:
    """Matches the batch predicate. No table or inverse is taken on faith."""
    if not 3 <= order < n < (order + 1)**2:
        return False
    pool, edges = network(order)
    if labels.keys() != pool or any(not 0 <= y < n for y in labels.values()):
        return False
    if labels[0] != 1 or labels[order] != 1:
        return False
    if any(labels[a] * labels[b] % n != labels[c] for a, b, c in edges):
        return False
    prod = 1
    for r in factors(order):
        prod = prod * max(0, labels[order // r] - 1) % n
    return gcd(n, prod) == 1


def orbit(n: int, x: int) -> tuple[int, dict[int, int]]:
    """Exponential in the bit length. Only used to supply test witnesses."""
    if not 1 < n <= 100_000 or gcd(x, n) != 1:
        raise ValueError("small unit required")
    y = 1
    for order in range(1, n):
        y = y * x % n
        if y == 1:
            break
    else:
        raise ArithmeticError("unit did not return")
    _, links = network(order)
    lab = {0: 1, 1: x % n, 2: x * x % n}
    for a, b, c in links[1:]:
        lab[c] = lab[a] * lab[b] % n
    return order, lab


def determinant(edges: Sequence[tuple[int, int, int]]) -> int:
    """Exact fraction-free elimination with row swaps."""
    n = len(edges)
    if not 1 <= n <= 64 or any(not 0 <= i < n for edge in edges for i in edge):
        raise ValueError("expected a small square diagram")
    mat = [[int(a == j) + int(b == j) - int(c == j) for j in range(n)]
           for a, b, c in edges]
    prev, sign = 1, 1
    for j in range(n - 1):
        if not mat[j][j]:
            k = next((k for k in range(j + 1, n) if mat[k][j]), None)
            if k is None:
                return 0
            mat[j], mat[k] = mat[k], mat[j]
            sign = -sign
        d = mat[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                mat[i][k], rem = divmod(mat[i][k] * d - mat[i][j] * mat[j][k], prev)
                if rem:
                    raise ArithmeticError("inexact determinant division")
        prev = d
    return sign * mat[-1][-1]


def cyclic(n: int, xs: Sequence[int], edges: Sequence[tuple[int, int, int]]) -> bool:
    if n < 2 or len(xs) != len(edges) or not xs:
        return False
    if any(x <= 0 or gcd(n, x) != 1 for x in xs) or gcd(n, xs[0] - 1) != 1:
        return False
    d = abs(determinant(edges))
    if n >= (d + 1)**2 or not trial_prime(d):
        return False
    return all((xs[a] * xs[b] - xs[c]) % n == 0 for a, b, c in edges)


def find(n: int) -> dict | None:
    """Small exhaustive sample only. Uses no assumption that n is prime."""
    if not 2 <= n <= 47:
        raise ValueError("tiny cyclic search only")
    candidates = sorted({x * x % n for x in range(2, n // 2 + 1)
                         if gcd(x, n) == gcd(x * x - 1, n) == 1})
    for size in range(3, min(7, len(candidates)) + 1):
        for xs in combinations(candidates, size):
            idx = {x: i for i, x in enumerate(xs)}
            rows = [(i, j, idx[y]) for i, j in combinations(range(size), 2)
                    if (y := xs[i] * xs[j] % n) in idx]
            if len(rows) < size:
                continue
            for edges in combinations(rows, size):
                if cyclic(n, xs, edges):
                    return dict(n=n, labels=xs, triples=edges, determinant=determinant(edges))
    return None


if __name__ == "__main__":
    print(json.dumps([find(n) for n in (11, 23, 47)]))
