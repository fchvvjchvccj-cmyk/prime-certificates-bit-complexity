"""仅在云端运行。构造带私有分裂素数的有限字，逐项复核空集作对照。"""
from math import isqrt, gcd, prod
from random import Random
from cubic_symbol import symbol, beta, norm, ds, local
from cubic_gate import prime_small


def tagged(n, size, count, floor, rng):
    # 分解只涉及公开选择的模数。无需知道任何范数的完整分解。
    r = floor+1
    tags, seeds = [], []
    while len(tags) < count:
        if r % 3 == 1 and prime_small(r) and n % r:
            root = next(y for i in range(2, r) if (y := pow(i, (r-1)//3, r)) != 1)
            t = (-pow(n, -1, r)-root) % r
            z = t+r*rng.randrange(size//r)
            assert 0 <= z < size
            tags.append(r)
            seeds.append(z)
        r += 1
    return tags, seeds


def private(n, tags, seeds):
    for i, r in enumerate(tags):
        for j, z in enumerate(seeds):
            g = norm(beta(n, z))
            if (g % r == 0) != (i == j) or g % (r*r) == 0:
                return False
    return True


def run(n, floor, rng):
    assert prime_small(n)
    b, X = n.bit_length(), isqrt(n)
    L, k = (b+1)//2+(b-1).bit_length(), (b+2)//3+4
    tags, seeds = tagged(n, 2**L, k, floor, rng)
    assert private(n, tags, seeds)
    N = prod(norm(beta(n, z)) for z in seeds)
    live = ds(n)
    prime_rows = [d for d in live if d > X//2 and prime_small(d) and gcd(d, N) == 1]
    stats, checks = [len(live)], 0
    for z in seeds:
        checks += len(live)
        live = [d for d in live if symbol(beta(n, z), d) == 0]
        stats.append(len(live))
    assert not live
    print('n,b,L,k,tags', n, b, L, k, tags)
    print('seeds', seeds)
    print('survivors,checked,large primes,minimum boxes', stats, checks, len(prime_rows),
          (len(prime_rows)+X//min(tags))//(1+X//min(tags)))


def second():
    # 以全部平移的平方和复查 CRT 相关上界，不使用概率替代空集判定。
    for P in (5, 7, 11, 13, 35, 55, 77, 385, 1001):
        qs = [q for q in range(5, P+1) if not P % q and prime_small(q)]
        n = 1009
        f = [symbol(beta(n, z), P) for z in range(P)]
        for W in (2, 7, 18, 40, P+3):
            c = [sum(2 if f[(z+i) % P] == 0 else -1 if f[(z+i) % P] is not None else 0
                     for i in range(W)) for z in range(P)]
            up = sum(t*t for t in c)-4*P*W
            assert up <= 0 or up*up <= (8*W*W*4**len(qs))**2*P
        for p in qs:
            for a in (1, 2):
                for t in range(p):
                    # 局部相关用两维整数对表示，避免浮点舍入。
                    if not t:
                        continue
                    hist = [0, 0, 0]
                    for x in range(p):
                        u = local(beta(n, x), p)
                        v = local(beta(n, x+t), p)
                        if u is not None and v is not None:
                            hist[(a*(u-v)) % 3] += 1
                    assert norm((hist[0]-hist[2], hist[1]-hist[2])) <= 9*p
    print('second moment and local correlations ok')


if __name__ == '__main__':
    rand = Random(1213)
    run(2**31-1, isqrt(2**31-1), rand)
    second()
