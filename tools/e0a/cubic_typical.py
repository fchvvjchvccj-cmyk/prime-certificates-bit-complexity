"""云端独立穷举小范围，分解仅用于测量私有素因子，未参与抽样。"""
from collections import Counter
from math import isqrt, prod
from random import Random
from itertools import product
from cubic_symbol import beta, norm, surviving
from cubic_gate import prime_small


def primes(u):
    a = bytearray(b"\1")*(u+1)
    for i in range(2, isqrt(u)+1):
        if a[i]:
            a[i*i::i] = bytes((u-i*i)//i+1)
    return [i for i in range(2, u+1) if a[i]]


def factor(m, ps):
    out = {}
    for p in ps:
        if p*p > m:
            break
        while m % p == 0:
            out[p] = out.get(p, 0)+1
            m //= p
    if m > 1:
        out[m] = 1
    return out


def check(n):
    assert prime_small(n)
    b = n.bit_length()
    x, k, L = isqrt(n), (b+2)//3+4, (b+1)//2+(b-1).bit_length()
    M = 1 << L
    assert 64*n*(M+1) < n**3
    ps = primes(n*(M+1))
    fs, rad = [], Counter()
    for z in range(M):
        v = norm(beta(n, z))
        f = factor(v, ps)
        assert prod(p**e for p, e in f.items()) == v
        assert all(p == 3 or p % 3 == 1 for p in f)
        fs.append(f)
        rad[tuple(p for p, e in f.items() if p != 3 and e % 3)] += 1
    assert all(c <= 162*4**len(a) for a, c in rad.items())
    # 对文档的多重度主项作有限交叉检验。
    for Y in (1, 3, 10, x, M):
        cutoff = sum(c for a, c in rad.items() if prod(a) <= Y)
        assert cutoff <= 162*sum(4**len(factor(r, ps)) for r in range(1, Y+1))
    for s in range(1, 9):
        for z in range(M-s):
            assert all(s*(s*s+3) % p == 0 for p in fs[z].keys() & fs[z+s].keys())
    def private(zs):
        count = Counter(p for z in zs for p in fs[z])
        return [[p for p, e in fs[z].items() if p != 3 and e % 3 and count[p] == 1]
                for z in zs]

    print("n X k M supports maxMultiplicity", n, x, k, M, len(rad), max(rad.values()))
    if n == 127:
        cnt = Counter()
        for a, c in product(range(M), repeat=2):
            row = private([a, c])
            empty = not surviving(n, [a, c])
            large = min(map(prod, row)) > x
            cnt[empty, large] += 1
        print("all-pairs (empty,private>X)", sorted(cnt.items()))

    rng = Random(20261213+n)
    seen = {}
    for h in (1, 3):
        stat = Counter()
        for _ in range(512):
            zs = []
            while len(zs) < k:
                start = rng.randrange(M if h == 1 else M//2)
                zs.extend(range(start, start+h))
            zs = zs[:k]
            row = private(zs)
            empty = not surviving(n, zs)
            large = min(map(prod, row)) > x
            stat[empty, large] += 1
            if large and any(max(r) <= x for r in row):
                seen.setdefault("product", (zs, row))
            if empty and len(set(zs)) == k and not all(row):
                seen.setdefault("missing", (zs, row))
        print("sample h", h, sorted(stat.items()))
    # 按支撑找极端字，和均匀样本分开记录。
    for a in range(M):
        rest = [i for i in range(M) if i != a]
        for p, e in fs[a].items():
            if p != 3 and e % 3:
                pick = next((i for i in rest if p in fs[i]), None)
                if pick is None:
                    break
                rest.remove(pick)
        else:
            lost = set(range(M))-set(rest)
            zs = sorted(lost)+rest[:k-len(lost)]
            if len(zs) == k and not surviving(n, zs) and not all(private(zs)):
                seen.setdefault("missing", (zs, private(zs)))
                break
    assert "missing" in seen
    print("forced", seen)
    for z, f in enumerate(fs):
        if any(e % 3 == 0 for p, e in f.items() if p != 3):
            print("inactive", z, f)
            break


if __name__ == "__main__":
    for modulus in (127, 1009, 8191):
        check(modulus)
