"""云端实验。全窗口整数格规约，二进根分支和独立短式见证，不依赖外部数论库。"""
from math import comb, gcd, prod
from itertools import count
from random import Random
import cubic_gate as cg


def cert_f():
    # 用完整的 F-1 验证 F，本段只为构造测试数据。
    from cubic_recover import factors
    for t in count(2**45):
        f = t*t+t+1
        if pow(2, f-1, f) != 1:
            continue
        fac = list(factors(t))+list(factors(t+1))
        if all(any(pow(a, f-1, f) == 1 and gcd(pow(a, (f-1)//p, f)-1, f) == 1
                   for a in range(2, 100)) for p in fac):
            return t, f, fac


def proth(t, f):
    # 挑选接近三成门槛且 Shanks 零参数方向正确的素数。
    for e in range(198, 151, -1):
        c = (t-1)*pow(2, -e, f) % f
        c += (((1 << (299-e))-c+f-1)//f)*f
        for k in range(c, 1 << (300-e), f):
            n = (k << e)+1
            if k % 2 and n % 9 in (2, 7) and pow(3, (n-1)//2, n) == n-1:
                assert k < 1 << e and n.bit_length() == 300
                return n, e
    raise AssertionError


def point(n, t, f):
    cg.n, cg.t = n, 0
    assert n % f == t and f == t*t+t+1 and cg.norm(cg.X) == 1
    a, b = cg.divide(n, -1, t, 1)
    for seed in range(8):
        z = cg.X if not seed else cg.seed(seed)
        v = cg.act(z, a, b)
        if gcd(v[1], n) == 1:
            assert cg.power(v, t) == cg.sig(v) and cg.norm(v) == 1
            assert cg.power(v, f) == cg.ONE
            print("point", seed, v, "projection", a.bit_length(), b.bit_length())
            return
    raise AssertionError


def exact(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def taylor(v, a, i):
    return sum(v[j]*comb(j, i)*a**(j-i) for j in range(i, len(v)))


def basis(n, f, a, s):
    d = 2*s+1
    r = [n**max(0, s-i) for i in range(d)]
    # 通用逆元供交叉核对，三次模数实际用有限几何级数。
    inv = n*n*sum((1-n**3)**j for j in range(2*s)) if (n**3-1) % f == 0 else pow(n, -1, f**(2*s))
    assert n*inv % f**(2*s) == 1
    rows = []
    for j in range(d):
        v = [0]*d
        v[j] = f**(2*s-j)
        for i in reversed(range(j)):
            v[i] = -taylor([x*y for x, y in zip(v, r)], a, i)*inv**max(0, s-i) % f**(2*s-i)
        rows.append(v)
    return rows, r


def gram(b):
    return [[sum(x*y for x, y in zip(r, s)) for s in b] for r in b]


def gs(b):
    # 独立真值用无分数消元。l[k][j] 的分母是 delta[j+1]。
    l = gram(b)
    d = len(l)
    delta = [1]
    for j in range(d):
        for i in range(j+1, d):
            for h in range(j+1, d):
                l[i][h] = exact(l[j][j]*l[i][h]-l[i][j]*l[j][h], delta[j])
        delta.append(l[j][j])
    return delta, l


def nearest(a, b):
    q, r = divmod(abs(a), b)
    return (1 if a >= 0 else -1)*(q+(2*r > b))


def reduce(b, mirror=None):
    d = len(b)
    delta, l = gs(b)
    charge = sum(x.bit_length() for x in delta)
    loss = swaps = bits = steps = 0
    while True:
        for k in range(1, d):
            for j in reversed(range(k)):
                q = nearest(l[k][j], delta[j+1])
                bits += abs(q).bit_length()
                steps += 1
                if not q:
                    continue
                b[k] = [x-q*y for x, y in zip(b[k], b[j])]
                if mirror:
                    mirror.shear(k, j, q)
                l[k][j] -= q*delta[j+1]
                for h in range(j):
                    l[k][h] -= q*l[j][h]
        if mirror:
            mirror.check(delta, l)
        for i in range(d-1):
            a, r, c = delta[i:i+3]
            u = l[i+1][i]
            v = exact(a*c+u*u, r)
            if 4*v < 3*r:
                break
        else:
            break
        swaps += 1
        e = max(0, r.bit_length()-v.bit_length())
        e += (v << e) < r
        assert r <= v << e < 2*r and (v**4 << e) <= r**4
        loss += e
        delta[i+1] = v
        b[i], b[i+1] = b[i+1], b[i]
        if mirror:
            mirror.swap(i)
        for j in range(i):
            l[i][j], l[i+1][j] = l[i+1][j], l[i][j]
        for k in range(i+2, d):
            x, y = l[k][i], l[k][i+1]
            l[k][i], l[k][i+1] = exact(u*x+a*y, r), exact(c*x-u*y, r)
    assert swaps <= loss <= 4*charge
    ref, check = gs(b)
    assert delta == ref and all(l[i][:i] == check[i][:i] for i in range(d))
    assert all(2*abs(l[i][j]) <= ref[j+1] for i in range(d) for j in range(i))
    assert sum(z*z for z in b[0])**d <= 2**(d*(d-1)//2)*ref[-1]
    return b[0], (swaps, loss, steps, bits)


def primitive(v):
    k = min((x & -x).bit_length()-1 for x in v if x)
    return [x >> k for x in v], k


def roots(v, b):
    # 低位优先。每层只留下有效模二次数为正的非末端节点。
    a, _ = primitive(v)
    live = [(a, 0)]
    peak = 0
    for depth in range(b):
        nxt = []
        for w, r in live:
            for c in (0, 1):
                t = [taylor(w, c, i) for i in range(len(w))]
                m = next(i for i, x in enumerate(t) if x % 2)
                if not m:
                    continue
                u, k = primitive([x << i for i, x in enumerate(t)])
                deg = max(i for i, x in enumerate(u) if x % 2)
                assert deg <= k <= m
                if deg or (depth+1 == b and u[0] == 0):
                    nxt.append((u, r+(c << depth)))
        live = nxt
        peak = max(peak, len(live))
        assert len(live) <= len(v)-1
        if not live:
            break
    return [r for w, r in live if w[0] == 0], peak


def one(n, f, a, s, U, V, data, mirror=None):
    d = 2*s+1
    rows, r = data
    weights = [V**max(0, s-i)*U**max(0, i-s) for i in range(d)]
    b = [[x*y for x, y in zip(row, weights)] for row in rows]
    assert prod(b[i][i] for i in range(d)) == f**(s*d)*(U*V)**(s*(s+1)//2)
    if mirror:
        mirror.init(b)
    z, stat = reduce(b, mirror)
    assert d**d*2**(s*d)*(U*V)**(s*(s+1)) < f**(2*s*d)
    assert 0 < sum(map(abs, z)) < f**(2*s)
    v = [exact(x, y)*c for x, y, c in zip(z, weights, r)]
    assert all(taylor(v, a, j) % f**(2*s-j) == 0 for j in range(d))
    found, peak = roots(v, n.bit_length())
    assert all(taylor(v, x, 0) == 0 for x in found)
    return found, peak, stat


def run(n, f, s=3, J=32):
    b = n.bit_length()
    h = (b+J-1)//J
    total, peak, trials, hits = [0]*4, 0, 0, set()
    for a in sorted({1, n % f, n*n % f}):
        data = basis(n, f, a, s)
        for j in range(J):
            if j*h >= b:
                break
            U, V = 1 << ((j+1)*h), 1 << (b-j*h)
            found, p, stat = one(n, f, a, s, U, V, data)
            peak = max(peak, p)
            total = [x+y for x, y in zip(total, stat)]
            trials += len(found)
            for x in found:
                if 1 << (j*h) <= x < U and 1 < x < n and x % f == a and n % x == 0:
                    hits.add(x)
    print("n", n, "clock", total, "peak", peak, "roots", trials, "hits", sorted(hits), flush=True)
    return hits


def main():
    t, f, fac = cert_f()
    n, e = proth(t, f)
    print("t F factors(F-1) proth_e", t, f, fac, e, flush=True)
    assert f**10 >= n**3
    point(n, t, f)
    assert f**3 < n and not run(n, f)
    # 素因子 1 模 F，余因子为 t 模 F，位数与正例一致。
    for k in count(2, 2):
        p = 1+k*f
        if (k*f) % 2 == 0 and pow(2, p-1, p) == 1 and gcd(pow(2, k, p)-1, p) == 1 and f*f > p:
            break
    y = t+f*((n//p-t)//f)
    while gcd(y, 6) != 1:
        y -= f
    bad = p*y
    assert bad.bit_length() == 300 and bad % f == t and bad**3 <= f**10
    assert gcd(bad, 6) == 1 and {p, y} <= run(bad, f)
    rng = Random(1213)
    for _ in range(120):
        v = [rng.randrange(-8, 9) for _ in range(7)]
        v[-1] = 1
        assert sorted(roots(v, 7)[0]) == [i for i in range(128) if taylor(v, i, 0) == 0]
    for v in ([0, 0, 0, 0, 0, 0, 1], [1, -6, 15, -20, 15, -6, 1], [0, -2, 1]):
        assert sorted(roots(v, 7)[0]) == [i for i in range(128) if taylor(v, i, 0) == 0]


if __name__ == "__main__":
    main()
