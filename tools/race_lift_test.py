"""以全环、直接分裂点和逐因子共轭三条独立路径复核。"""
from itertools import islice
from random import Random

from race_jac_blocks import act
from race_lift import (Counter, Reject, PeriodLift, Tower, bands, choose_tags,
                       factors, fmpz_mod_poly_ctx, fmpz_poly, fold,
                       gcd, indices, jacobi_blocks, kernel, prime, prod,
                       progression, require, split_root, verify)

BAD = (15, 77, 125, 143, 899, 1105, 5459, 294409, 118901521)


def point(r):
    return next(i for i in range(1+r, 1000*r, r) if prime(i))


def direct_root(r, p, w, M):
    q = p
    while q < M:
        q *= q
        w = (w-(pow(w, r, q)-1)*pow(r*pow(w, r-1, q), -1, q)) % q
    require(pow(w, r, q) == 1 and w != 1)
    return w


def identities():
    counts = Counter()
    for r in (3, 5, 7, 11, 13, 17, 19, 31):
        logs, _ = indices(r)
        ctx = fmpz_mod_poly_ctx(125)
        phi = ctx([1]*r)
        for t in range(1, r):
            if (r-1) % t:
                continue
            # 在全分圆域系数环里逐个计算 Z 的每个坐标。
            G = [ctx([int(i != 0 and logs[i] % t == j) for i in range(r)])
                 for j in range(t)]
            for u in range(t):
                for v in range(t):
                    left, right = [ctx([]) for _ in G], [ctx([]) for _ in G]
                    mult = kernel(logs, t, u, v)
                    for i in range(t):
                        for j in range(t):
                            a = (i*u+j*v) % t
                            left[a] = left[a]+G[i]*G[j]
                            a = (i*(u+v)+j) % t
                            right[a] = right[a]+G[i]*mult[j]
                    require(all((x-y) % phi == ctx([]) for x, y in zip(left, right)))
                    counts["全部"] += 1
                    if (u+v) % t == 0:
                        counts["退化"] += 1
                        if u == 1:
                            for i, x in enumerate(left):
                                require(x % phi == ctx([r*int(i == logs[-1] % t)-(r-1)//t]))
    print("环恒等式", counts)


def products():
    rng, count = Random(3901), Counter()
    for r in (3, 5, 7, 11, 13, 19, 31, 43, 61, 97, 127):
        logs, powers = indices(r)
        p = point(r)
        w = split_root(r, p)
        for t in range(1, r):
            if (r-1) % t:
                continue
            for n in BAD+(2, 101**2, 65537, 2**127-1, p*p):
                K = PeriodLift(n, logs, t, p, w)
                root = direct_root(r, p, w, K.mod)
                ref = [0]*t
                for i in range(1, r):
                    slot = logs[i] % t
                    ref[slot] = (ref[slot]+pow(root, i, K.mod)) % K.mod
                require(all(ref[j] == int(K.g[j]) for j in range(t)))
                require(K.mod > 2*r*n*n)
                count["提升"] += 1
                count["维数超位长"] += int(t > n.bit_length())
                count["偶"] += int(t % 2 == 0)
                a, b = [[rng.randrange(n) for _ in range(t)] for _ in range(2)]
                for x, y in ((a, b), ([n-1]*t, [n-1]*t), ([0]*t, a)):
                    full = [fmpz_poly([0]+[v[logs[i] % t] for i in range(1, r)])
                            for v in (x, y)]
                    z = fold(full[0], full[1], r)
                    want = [int(z[powers[i]]-z[0]) for i in range(t)]
                    require(K.recover(x, y) == want)
                    count["乘积"] += 1
                    count["负坐标"] += int(min(want) < 0)
                require(K.mul(a, [n-1]*t) == a)
    print("整基有符号乘积", count)


def norms():
    count, widths = Counter(), []
    for r, D, chain in [(13, 2, [2]), (31, 2, [3]), (43, 6, [7]), (61, 4, [3, 5]),
                        (97, 6, [2, 2, 2]), (127, 2, [3, 3]), (211, 6, [5]),
                        (421, 2, [2, 3, 5]), (19, 18, [1]), (331, 2, [15])]:
        ps = list(islice(progression(100000, r), 3))
        require(len(ps) == 3)
        for n in BAD+(65537, 2**127-1):
            if n % r == 0 or any(n % p == 0 for p in ps):
                continue
            K = Tower(n, r, D, chain, ps[0], ps[-1])
            ctx = fmpz_mod_poly_ctx(n)
            phi = ctx([1]*r)
            for p in ps:
                c = jacobi_blocks(p, r)[1]
                got = K.norm(c)
                raw, want = ctx(c), ctx([1])
                for i in range(1, r):
                    if pow(i, (r-1)//D, r) == 1:
                        want = want*act(raw, i, r, ctx) % phi
                expanded = ctx([0]+[got[K.logs[j] % D] for j in range(1, r)])
                require(expanded % phi == want)
                truth = want.pow_mod(n, phi) == act(want, n % r, r, ctx) % phi
                require(K.top(p) == truth and (truth or n in BAD))
                count["逐因子"] += 1
                count["多层"] += int(len(chain) > 1)
                count["大维"] += int(D > n.bit_length())
            width = K.cost["width"]
            require(width <= chain[0]*ps[-1].bit_length())
            if n == 65537:
                widths.append((r, chain[0], width, chain[0]*ps[-1].bit_length()))
    print("传递顶验", count, "首层位宽", widths)


def tags():
    tags = [17, 19, 23, 29, 31]
    r = next(1+2*k*prod(tags) for k in range(1, 2000, 2)
             if gcd(k, prod(tags)) == 1 and prime(1+2*k*prod(tags)))
    gen = next(a for a in range(2, r) if all(pow(a, (r-1)//i, r) != 1 for i in factors(r-1)))
    total = Counter()
    for mask in range(1, 32):
        e = prod(l for i, l in enumerate(tags) if mask >> i & 1)
        x = pow(gen, (r-1)//e, r)
        for lower in (2, 17, 32, 600, 17**3):
            if e >= lower:
                m, F = choose_tags(x, r, tags, lower, 10000)
                require(e % m == 0 and m >= lower and (r-1) % (2*m*F) == 0)
                require(gcd(m, F) == 1)
                total[len(list(factors(m)))] += 1
    print("五标签", r, total)


def many():
    from race_lift_many import smallest, shape, decompose, census, path, bounds
    from race_split import signed_order
    for L in (16, 23, 48):
        k, low, high = bounds(2**16384, L)
        require(2 < low < high and k == 4*L)
    total = Counter()
    for y in (1000, 10000):
        for zone in ((2, 3, 23), (3, 3, 47), None):
            direct = 0
            for r in range(y//2, y+1):
                if not prime(r):
                    continue
                fac = decompose(r-1)
                tags = shape(fac, zone, 24)
                if tags is None:
                    continue
                direct += 1
                for n in (2, 3, 15, 77, 125, 118901521):
                    if n % r == 0:
                        continue
                    try:
                        D, d, chain = path(n % r, r, fac, tags, 3, 2)
                    except Reject:
                        continue
                    require((r-1) % (D*prod(chain)) == 0)
                    require(signed_order(pow(n, (r-1)//D, r), r)[0] == d)
                    total["有标签" if tags else "普通"] += 1
                    total["偶半次"] += int(D % 4 == 0)
            require(direct == census(smallest(y), zone, 24, y))
    print("短筛及多层投影", total)


def historical():
    n, r = 118901521, 23
    ps = list(progression(30000, r))
    K = Tower(n, r, 2, [1], ps[0], ps[-1])
    require(len(ps) == 65 and all(K.top(p) for p in ps))
    require(pow(n, 11, r) in (1, r-1))
    require(all(not verify(n, "1", many=m) for n in BAD for m in (False, True)))
    print("裸顶验误收", n, len(ps), "历史输入", BAD)


def sizes():
    for t in (256, 1024, 8192):
        b, w = 2**t, t+1
        rows = list(bands(b))
        margin = short = 0
        for j, lower, y, T, x in rows:
            require(T**3 >= lower and 2*T*lower <= y)
            short += int(T**11 <= y)
            require(b*(2*w**36*lower)**2*w**100 < y)
            if j > 2*x.bit_length()*(9*y.bit_length()+4) and w**2 > 10*x.bit_length():
                margin += 1
        print("名义位长", t, "档数", len(rows), "粗充分余量", margin, "十一重去重界不足", short)


if __name__ == "__main__":
    tags()
    identities()
    products()
    norms()
    historical()
    many()
    sizes()
