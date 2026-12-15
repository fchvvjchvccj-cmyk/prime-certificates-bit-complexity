"""Finite graph checks for the number of independent scalar quotients."""
from math import gcd


def distinct_residues(n, h, values, links, depth):
    """Check the hypotheses and return the actual modular endpoints."""
    if min(n, h, depth) <= 0 or h**(2*depth+1) >= n:
        raise ValueError("product range too large for this modulus")
    vertices = set()
    prod = 1
    for a, (i, j) in links.items():
        if not 1 < a <= h or gcd(prod, a) != 1:
            raise ValueError("multipliers must be pairwise coprime")
        if i not in values or j not in values:
            raise ValueError("missing endpoint")
        x, y = values[i] % n, values[j] % n
        if (x - a*y) % n or gcd(n, x*y) != 1:
            raise ValueError("not a unit ratio")
        prod *= a
        vertices.update((x, y))
    if len(vertices) >= 1 << depth:
        raise ValueError("depth not large enough")
    if len(links) > 2*len(vertices):
        raise ArithmeticError("sparsity theorem contradicted")
    return vertices


def bound(bits, quota):
    if bits < 131072 or not 1 <= quota <= bits**2 // 12:
        raise ValueError("unsupported quota")
    v = (quota+1) // 2
    return dict(bits=bits, target=quota, distinct_endpoints_at_least=v,
                full_writes_at_least=v*bits, average_bits_at_most=(11*bits**2//20)//v)
