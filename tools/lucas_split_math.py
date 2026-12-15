"""二三分离、独立起点、三部判据与定向终点计数。"""
from collections import Counter
from math import gcd, lcm, isqrt
from sys import argv

from lucas_weave_math import joint, directions, projected, Ring, jacobi
from lucas_ray_math import dickson as D
from lucas_span_math import companion as F
from lucas_span_check import field


def pair(x, steps, radix, n):
    # 每步同时更新第一类和第二类，乘积互相独立。
    d, f = x, 1
    for _ in range(steps):
        if radix == 2:
            d, f = (d*d-2) % n, d*f % n
        else:
            s = d*d % n
            d, f = (s-3)*d % n, (s-1)*f % n
    k = radix**steps
    assert d == D(x, k, n) and f == F(x, k, n)
    return d, f


def merge(x, y, u, v, n, w=None):
    a, c = 2**u, 3**v
    r, f = pair(x, u, 2, n)
    t, g = pair(y, v, 3, n)
    assert r == t == 1
    p, q = (x*x-4) % n, (y*y-4) % n
    assert (p*f*f+3) % n == (q*g*g+3) % n == 0
    s = -p*q*f*g*pow(3, -1, n) % n
    assert (s*s-p*q) % n == 0 and gcd(s, n) == 1
    out = []
    for sign in (1, -1):
        z = (x*y+sign*s)*pow(2, -1, n) % n
        assert (z*z-x*y*z+x*x+y*y-4) % n == 0
        assert D(z, a*c, n) == 1
        h = abs(c+sign*a)
        assert D(z, c, n) == D(x, h, n) and D(z, a, n) == D(y, h, n)
        if w is not None:
            assert z == D(w, h, n)
        inv = D(z, pow(h, -1, 6*a*c), n)
        assert D(inv, c, n) == x and D(inv, a, n) == y
        out.append(z)
    assert out[0] != out[1]
    return out


def independent(j, n):
    m, l = (n+1)//2**j, (n+1)//3**j
    t = 11*pow(7, -1, n) % n
    s = 167*pow(97, -1, n) % n
    d, f = joint(t, 1, m, n)
    assert d == D(t, m, n) and f == F(t, m, n)
    x = -(7*d+15*f)*pow(14, -1, n) % n
    y = -D(s, l, n) % n
    z = -D(s, (n+1)//9**j, n) % n
    assert D(z, 3**j, n) == y
    return x, y, z


def strip(p, q):
    # 两个整数邻域。第一项可先截断，省掉无用的长除。
    assert p >= 1 and q >= 2*(p+1) and p**3 <= q*q
    z = p*q
    n = z*z+z-1
    m0 = p*p//q
    trials = set()
    for m in range(max(1, m0-8), m0+9):
        rem = abs(p*p-q*m)
        if rem*q > 2*p**3+6*p*q:
            continue
        s = rem//p
        for x in range(max(1, s-6), s+7):
            for e in (1, -1):
                v = q*x+e
                if 1 < v < n:
                    trials.add(v)
    return sorted(d for d in trials if n % d == 0), len(trials)


def montgomery():
    # 任意低位掩码的统一估计只需控制每个完整像的好原像数。
    total = 0
    for k in (6, 9, 12):
        b = 1 << k
        v2 = lambda x: k if not x % b else (abs(x) & -abs(x)).bit_length()-1
        for a in range(5):
            for c in range(4):
                m = 2**a*3**c
                mult = -pow(107, -1, b)
                maps = [{} for _ in range(4)]
                for x in range(b):
                    d, f = joint(x, 1, m, b)
                    assert d == D(x, m, b)
                    if x % 2:
                        v = 2*a+v2(x*x-1) if c else a
                    else:
                        v = 2*a-1+v2(x) if a else 0
                    assert min(k, v) == v2(m*f)
                    for t, counts in enumerate(maps):
                        if v > t:
                            continue
                        key = (d*mult % b, x % (2 << t))
                        assert counts.setdefault(key, x % (b >> t)) == x % (b >> t)
                    total += 1
    print("蒙哥马利低位导数与分支", total)


def math():
    montgomery()
    chi = lambda x: (1, 35, 61).index(pow(x, 32, 97))
    hist = Counter((chi(x)+chi(1-x)) % 3 for x in range(2, 97))
    assert [hist[i] for i in range(3)] == [38, 27, 30]
    assert [chi(x) for x in (95, 25)] == [1, 2]
    print("特征和", hist, flush=True)
    for j in range(2, 105):
        if j % 6 not in (2, 4, 5):
            continue
        h = 6**j
        n = h**4+h*h-1
        assert n % 7 == 1 and n % 97 in (95, 25)
        a, c = 2**(j-1), 3**(j-1)
        x, y, z = independent(j, n)
        w, r, ok = field(j, (0, 0), n)
        assert r == a*c
        got = D(x, a, n) == D(y, c, n) == 1
        pure = D(z, 9**j//3, n) == 1 and not strip(4**j, 9**j)[0]
        base = -pow(13, -1, n) % n
        alt = D(base, (n+1)//(2*9**j), n)
        assert (D(alt, 9**j//3, n) == 1) == ok
        assert got == ok == pure
        if ok:
            print("原族", j, n, w, x, y, z, alt, merge(x, y, j-1, j-1, n))
            print("投影", merge(D(w, c, n), D(w, a, n), j-1, j-1, n, w))
    # 含非平凡幂零元、分量符号可各自选取的环。遍历所有输入对和整个二次纤维。
    for n in (37, 71, 37**2, 71**2, 37*71):
        aa, bb = ([x for x in range(n) if D(x, k, n) == 1] for k in (2, 3))
        union = set()
        for x in aa:
            for y in bb:
                p, q = merge(x, y, 1, 1, n)
                union.add(p)
                roots = [w for w in range(n) if (w*w-x*y*w+x*x+y*y-4) % n == 0]
                assert p in roots and q in roots and all(D(w, 6, n) == 1 for w in roots)
                assert len(roots) == (4 if n == 37*71 else 2)
        assert union == {w for w in range(n) if D(w, 6, n) == 1}
        assert len(union) == len(aa)*len(bb) > 0
        print("非域与对照", n, len(aa), len(bb), len(union), len(roots))


def exclude():
    # 一般参数的正负号、边界与直接小端枚举比对。
    cases = hits = 0
    for p in range(1, 126):
        for q in range(max(2*(p+1), isqrt(p**3-1)+1), 1550):
            n = p*q*(p*q+1)-1
            small = [q*k+e for k in range(1, p+1) for e in (1, -1) if n % (q*k+e) == 0]
            found, _ = strip(p, q)
            assert bool(small) == bool(found)
            if found and hits < 5:
                print("非空小端", p, q, n, found)
            cases += 1
            hits += bool(found)
    print("连续参数", cases, hits, flush=True)
    p = q = 1
    tested = []
    for j in range(1, 8193):
        p *= 4
        q *= 9
        if j > 1:
            bad, checks = strip(p, q)
            assert not bad
            if checks:
                tested.append((j, checks))
    print("三部窗口", j, tested)


def fields():
    h = 6**8
    n = h**4+h*h-1
    w, r, ok = field(8, (0, 0), n)
    assert ok
    # 下标 1+6u 固定六次根方向。每个键逐个检测，避免只核实总数。
    ks = [2, 3, 4, 6, 8, 9, 12, 27, 128, 216, 729, 2187]
    groups = [(2, 3), (8, 12, 27), (4, 6, 12), (128, 2187), (216, 729)]
    seen = [dict() for _ in ks]
    z = D(w, 6, n)
    prev, x = D(w, 5, n), w
    # 所有终点同时使用固定步长的二阶递推，并抽检直接乘幂。
    strides = [D(z, r//k, n) for k in ks]
    old = [D(prev, r//k, n) for k in ks]
    now = [D(x, r//k, n) for k in ks]
    count = Counter()
    words = set()
    for i in range(r):
        assert x not in words and D(x, r, n) == 1
        words.add(x)
        assert now[0]**2 % n == 3
        for pos, k in enumerate(ks):
            assert seen[pos].setdefault(now[pos], i % k) == i % k
            if i % 2017 == 0:
                assert now[pos] == D(x, r//k, n)
        for g in groups:
            if all(seen[ks.index(k)][now[ks.index(k)]] == 0 for k in g):
                count[g] += 1
        old, now = now, [(v*y-u) % n for v, y, u in zip(strides, now, old)]
        prev, x = x, (z*x-prev) % n
    assert x == w and [len(a) for a in seen] == ks
    assert count == {g: r//lcm(*g) for g in groups}
    assert sum(seen[0]) == n
    print("遍历全部字段", r, list(seen[0]), r//2, count)


def mixed():
    for u, v in ((276, 290), (286, 324), (324, 343)):
        a, c = 2**(u-1), 3**(v-1)
        h = 6*a*c
        n = h**4+h*h-1
        t = -pow(13, -1, n) % n
        w = D(t, h**3+h, n)
        x, y = D(w, c, n), D(w, a, n)
        assert D(t, (n+1)//6, n) == D(w, a*c, n) == 1
        m = merge(x, y, u-1, v-1, n, w)
        print("混合", u, v, n.bit_length(), n % 7, n % 97,
              *(s % 10**10 for s in (w, x, y, *m)), flush=True)


def legacy():
    from lucas_span_legacy import run
    from lucas_span_math import bijective
    bijective()
    run()
    directions()
    projected()
    assert Ring(3, 294409).probe(19, jacobi(19, 3))[:2] == (True, True)
    x, y = (D(5066, 2265//p, 9061) for p in (3, 5))
    assert x*y % 9061 == D(5066, 2265, 9061) == 0 and x*y != 0
    print("额外反例", 294409, 9061, x, y)


if __name__ == "__main__":
    {"math": math, "exclude": exclude, "mixed": mixed, "fields": fields, "legacy": legacy}[argv[1]]()
