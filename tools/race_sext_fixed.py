"""固定六次门。共用短幂表，多点求值后仅恢复完整碰撞对应的整数根。"""
from bisect import bisect_left
from math import gcd, isqrt
from flint import fmpz_mod_poly_ctx
from race_sext import Algebra, require


def product(R, xs):
    w = R.one
    for x in xs:
        w = R.mul(w, x)
    return w


def orbit(R):
    R.degree = 6
    r = R.r
    ri = R.mul(R.power(r, 5), R.conj(R.gamma)) if R.neg else None
    num, den = [], []
    for i in range(6):
        num.append(R.add(R.const(2 if R.neg else 1), r))
        if R.neg:
            den.append(R.add(R.const(2), ri))
            ri = R.mul(ri, R.conj(R.xi))
        r = R.mul(r, R.xi)

    def inverses(xs):
        w = product(R, xs)
        require(max(f.degree() for f in w) <= 0)
        u = R.inv_base(w)
        return [product(R, xs[:i]+xs[i+1:]+[u]) for i in range(6)]

    inv = inverses(num)
    if R.neg:
        g = [R.mul(a, b) for a, b in zip(num, inverses(den))]
        inv = [R.mul(a, b) for a, b in zip(den, inv)]
    else:
        g = num
    require(R.power(g[0], R.n) == (inv if R.neg else g)[1])
    u = product(R, [g[0], g[3], inv[1], inv[4]])
    return {3: R.power(u, 3), 6: product(R, [g[0], g[1], inv[3], inv[4]])}


def carriers(N):
    return {3: (N*N+N+1)//3, 6: N*N-N+1}


def smooth(N):
    c = N-1
    for p in (2, 3):
        while c % p == 0:
            c //= p
    return (N-1)//c, c


def near(a, r, bound):
    # 精确有理逼近。保留最后一个分母不超过上限的收敛分数。
    t, r0 = divmod(r, a)
    x, y, u, v = a, r0, 0, 1
    while y and abs(u-(x//y)*v) <= bound:
        w, z = divmod(x, y)
        x, y, u, v = y, z, v, u-w*v
    e = y if v > 0 else -y
    b = abs(v)
    return b, t*b+(b*r0-e)//a


def ceil(x, y):
    return -((-x)//y)


def rows(N, A, cost):
    # 每项给出加权和的整数区间及精确恢复二次式的系数。
    n = abs(N)
    K = 1
    while A**3*K**5 < n:
        K *= 2
    cost['K'] = K
    signs = (1, -1) if N < 0 else (1,)
    h = A*K*K
    for sign in signs:
        lo, hi = (2, h-1) if sign == 1 else (1-h, -2)
        end = (hi-1)//A
        for first in range(ceil(lo-1, A), end+1, K):
            yield 1, 0, 1, A, first, min(first+K-1, end)
    while h*h <= n:
        for j in range(K):
            x = h*(K+j)
            B = 1+isqrt(A*h*h*K//n)
            b, u = near(A*x*x, N*K*K-x*x, B)
            a = b+A*u
            cost['approx'] += 1
            err = ceil(A*h, B*K)+ceil(B*n, h*K*K)
            for sign in signs:
                center = sign*(a*x*x+b*N*K*K)
                off, step = a+b*N, A*A
                den = x*K
                lo = ceil(center-(err+off)*den, den*step)
                hi = (center+(err-off)*den)//(den*step)
                if lo <= hi:
                    yield a, b, off, step, lo, hi
        h *= 2


def recover(n, a, b, target, cost):
    N = n if n % 6 == 1 else -n
    cost['recover'] += 1
    if a == 0:
        require(target != 0 or b != 0)
        if target and b*N % target == 0:
            x = abs(b*N//target)
            require(not (1 < x < n and n % x == 0))
        return
    disc = target*target-4*a*b*N
    if disc < 0:
        return
    root = isqrt(disc)
    if root*root != disc:
        return
    for v in (target+root, target-root):
        if v % (2*a) == 0:
            x = abs(v//(2*a))
            require(not (1 < x < n and n % x == 0))


def convolution(R, f, g):
    # 两个多项式变量按步长 12 打包。底层普通卷积的 r 次数不超过 10。
    if min(len(f), len(g)) == 1:
        if len(g) == 1:
            f, g = g, f
        return [R.mul(f[0], y) for y in g]
    def pack(h):
        return tuple(R.C([int(y[t][i]) if i < 6 else 0 for y in h for i in range(12)])
                     for t in (0, 1))
    R.cost['conv'] += 1
    R.cost['conv_len'] += len(f)+len(g)
    p = R.raw(pack(f), pack(g))
    def part(k):
        return tuple(R.C([int(x[k+i]) for i in range(6)]) for x in p)
    return [R.add(part(12*i), R.raw(part(12*i+6), R.gamma)) for i in range(len(f)+len(g)-1)]


def tree(R, points):
    if len(points) == 1:
        return [R.scale(points[0], -1), R.one], None, None
    mid = len(points)//2
    l, r = tree(R, points[:mid]), tree(R, points[mid:])
    return convolution(R, l[0], r[0]), l, r


def remainder(R, f, g):
    # 首一除法。反向级数的常数项为一，牛顿法不需要逆元判定。
    k = len(f)-len(g)+1
    if k <= 0:
        return f
    w = [R.one]
    while len(w) < k:
        h = min(2*len(w), k)
        v = convolution(R, g[::-1][:h], w)[:h]
        v = [R.scale(x, -1) for x in v]
        v[0] = R.add(v[0], R.const(2))
        w = convolution(R, w, v)[:h]
    q = convolution(R, f[::-1][:k], w)[:k][::-1]
    return [R.sub(x, y) for x, y in zip(f, convolution(R, q, g))][:len(g)-1]


def evaluate(R, f, t):
    g, l, r = t
    v = remainder(R, f, g)
    if l is None:
        return [v[0]]
    return evaluate(R, v, l)+evaluate(R, v, r)


def key(v):
    return tuple(int(x[i]) for x in v for i in range(6))


def batch(R, v, P, data):
    if not data:
        return R.one
    L = max(hi-lo+1 for a, b, off, step, lo, hi, j in data)
    R.cost['babies'] += L
    babies = [R.one]
    for _ in range(1, L):
        babies.append(R.mul(babies[-1], v))
    table = sorted((key(t), i) for i, t in enumerate(babies))
    require(all(x[0] != y[0] for x, y in zip(table, table[1:])))
    points, hit = [], []
    for a, b, off, step, lo, hi, j in data:
        # x 与 y 的模 E 方向已经由真实因子决定。补齐尾部不影响可靠性。
        e = (a*pow(R.N, j, P)+b*pow(R.N, (1-j)%6, P)-off)*pow(step, -1, P)-lo
        w = R.power(v, e % P)
        points.append(w)
        k = key(w)
        h = bisect_left(table, (k, -1))
        equal = h < L and table[h][0] == k
        hit.append(equal)
        if equal:
            recover(R.n, a, b, off+step*(lo+table[h][1]), R.cost)
    R.cost['giants'] += len(points)
    f = tree(R, babies)[0]
    t = tree(R, points)
    vals = evaluate(R, f, t)
    if any(hit):
        der = evaluate(R, [R.scale(x, j) for j, x in enumerate(f) if j], t)
        vals = [d if h else x for d, h, x in zip(der, hit, vals)]
    return product(R, vals)


def refine(A, c, row, j):
    # 真乘子为 c*j 和 c*(1-j) 模六。进位也有确定的模六余数。
    a, b, off, step, lo, hi = row
    i, k = c*j, c*(1-j)
    r = (i if step == A else ((a-b)//A)*i-b*i*k) % 6
    lo, hi = ceil(lo-r, 6), (hi-r)//6
    if lo <= hi:
        return a, b, off+step*r, step*6, lo, hi, j


def public_covers(N, cost):
    # 整数版为各方向分别建首一树。覆盖可以饱和，外验另用导数删项。
    A, c = smooth(N)
    P = carriers(N)
    groups = {(ell, m): [] for ell in (0, 2, 4) for m in P}
    for row in rows(N, A, cost):
        for j in range(6):
            item = refine(A, c, row, j)
            if not item:
                continue
            a, b, off, step, lo, hi, _ = item
            ell = j if j%2 == 0 else (1-j)%6
            for m, p in P.items():
                e = (a*pow(N, j, p)+b*pow(N, (1-j)%6, p)-off)*pow(step, -1, p)-lo
                groups[ell, m].append((e%p, hi-lo+1))
    out = {}
    for k, entries in groups.items():
        p = P[k[1]]
        if not entries:
            out[k] = 1
            continue
        ctx = fmpz_mod_poly_ctx(p)
        level = [ctx([-i, 1]) for i in range(max(d for _, d in entries))]
        while len(level) > 1:
            level = [level[i]*level[i+1] for i in range(0, len(level)-1, 2)] + (
                level[-1:] if len(level)%2 else [])
        values = level[0].multipoint_evaluate([e for e, _ in entries])
        w = 1
        for z in values:
            w = w*int(z)%p
        out[k] = gcd(w, p)
    return out


def fixed(n, seed, cost):
    R = Algebra(n, seed, cost)
    v = orbit(R)
    A, c = smooth(R.N)
    P = carriers(R.N)
    data = {3: [], 6: []}
    for row in rows(R.N, A, cost):
        for j in range(6):
            # j 和 1-j 对应同一偶方向。用六次投影排除偶方向 4。
            ell = j if j % 2 == 0 else (1-j) % 6
            m = 6 if ell == 4 else 3
            narrow = refine(A, c, row, j)
            if narrow:
                data[m].append(narrow)
    require(product(R, [batch(R, v[m], P[m], data[m]) for m in (3, 6)]) != R.zero)
