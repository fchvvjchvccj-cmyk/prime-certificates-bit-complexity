"""非等宽整数折回、带精度保证的卷积、轨道的整数核以及联合商。"""
from collections import defaultdict
from math import comb
from random import Random
from sys import argv


def conv(x, y):
    # 二分卷积按二幂补零。所有运算都在整数上进行。
    n = len(x)
    if n <= 8:
        z = [0]*(2*n)
        for i, a in enumerate(x):
            for k, b in enumerate(y):
                z[i+k] += a*b
        return z
    h = n//2
    l, r = conv(x[:h], y[:h]), conv(x[h:], y[h:])
    v = conv([a+b for a, b in zip(x[:h], x[h:])],
             [a+b for a, b in zip(y[:h], y[h:])])
    z = l+r
    for i in range(n):
        z[h+i] += v[i]-l[i]-r[i]
    return z


def weights(j, r, t):
    # 真值为 6 的有理数次幂，用单边定点连乘。误差在报告中估计。
    s = 1 << (1024*r*t).bit_length()
    u = [s]

    def power(a):
        p = s
        for bit in bin(r)[2:]:
            p = p*p//s
            if bit == '1':
                p = p*a//s
            if p > 7*s:
                return 7*s
        return p

    # 充分大的保护精度，比较只需在 1 到 6 之间二分。
    f = 1 << (256*r*r*s).bit_length()
    s, small = f, s
    l, h = s, 6*s+1
    while l+1 < h:
        m = (l+h)//2
        if power(m) <= 6*s:
            l = m
        else:
            h = m
    z = s
    for _ in range(1, r):
        z = z*l//s
        u.append(z*small//s)
    return small, [u[(-i*j) % r] for i in range(8*r)]


def twist(j, r, a, b):
    n = 1 << (4*r-1).bit_length()
    t = max(1, max(map(abs, a))*max(map(abs, b)))
    s, w = weights(j, r, t)
    x = [u*v for u, v in zip(a, w)]+[0]*(n-4*r)
    y = [u*v for u, v in zip(b, w)]+[0]*(n-4*r)
    z = conv(x, y)
    return [(2*v+s*u)//(2*s*u) for u, v in zip(w, z)]


def raw(j, r, a, b):
    c = [0]*(8*r)
    for i, u in enumerate(a):
        for k, v in enumerate(b):
            c[i+k] += (6 if (-i*j) % r+(-k*j) % r >= r else 1)*u*v
    return c


def fold(c, r):
    out = [0]*(4*r)
    for i in range(r):
        a, b, d, e, f, g, h, k = c[i::r]
        out[i::r] = [a+f-h, b+g-k, d-f+2*h, e-g+2*k]
    return out


def grid():
    rng = Random(41)
    ctr = calls = 0
    for r in (1, 2, 3, 4, 5, 7, 11, 16, 19, 32, 41):
        for j in sorted({r, r+1, 2*r-1, 3*r+2, 12*r+r//2, 14*r+1}):
            w = [6**((i*j+r-1)//r) for i in range(4*r+1)]
            base = [b//a for a, b in zip(w, w[1:])]
            n = w[-1]+w[2*r]-1

            def value(a):
                return sum(u*v for u, v in zip(a, w)) % n

            for _ in range(3):
                a = [rng.randrange(-q, 2*q) for q in base]
                b = [rng.randrange(q) for q in base]
                p = twist(j, r, a, b)
                assert p == raw(j, r, a, b)
                assert value(fold(p, r)) == value(a)*value(b) % n
                ctr += 1
                q = 36
                if min(base) < 8192*r*q:
                    continue
                z = [0]*(4*r)
                power = 1
                while power*q <= max(base)-1:
                    power *= q
                while power:
                    d = [u//power % q for u in b]
                    s = [q*v+t for v, t in zip(z, fold(twist(j, r, a, d), r))]
                    h, l = zip(*(divmod(v, t) for v, t in zip(s, base)))
                    assert max(map(abs, h)) <= 2317*r*q
                    z = [u+v for u, v in zip(l, [h[-1]]+list(h[:-1]))]
                    z[2*r] -= h[-1]
                    assert all(-t < v < 2*t for t, v in zip(base, z))
                    power //= q
                    calls += 1
                end = sum(u*v for u, v in zip(z, w))
                assert -n < end < 2*n and end % n == value(a)*value(b) % n
    print("卷积和延迟折回", ctr, calls)


def reduce_exp(e, r):
    k, a = divmod(e, r)
    x, y = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)][k % 6]
    return a, x, y


def kernel():
    # 交替使用两个方向的整数递推，对照 Laurent 展开与饱和核协体积。
    from fractions import Fraction

    def add(a, b, scale):
        z = a+[0]*(max(len(a), len(b))-len(a))
        for k, x in enumerate(b):
            z[k] += scale*x
        return z

    count = tests = 0
    t = [[0], [1]]
    for _ in range(2, 74):
        t.append(add([0]+t[-1], t[-2], -1))
    for e in range(-72, 73):
        a, b = ([-v for v in t[e-1]], t[e]) if e > 0 else (t[1-e], [-v for v in t[-e]])
        z = defaultdict(int)
        for shift, poly in enumerate((a, b)):
            for k, c in enumerate(poly):
                for i in range(k+1):
                    z[shift+k-2*i] += comb(k, i)*c
        assert {i: x for i, x in z.items() if x} == {e: 1}
        count += 1
    for r in (1, 2, 3, 4, 6, 9, 12, 18, 24):
        for low, high in ((-2*r, 3*r), (-5*r, 5*r), (-1, 7), (0, 2*r-1)):
            by_class = defaultdict(list)
            for i in range(low, high+1):
                a, x, y = reduce_exp(i, r)
                by_class[a].append((x, y))
            for cols in by_class.values():
                n = len(cols)
                a, b = cols[0]
                j = next((i for i, (x, y) in enumerate(cols) if a*y-b*x), None)
                idx = [0] if j is None else [0, j]
                vec = []
                for k, (x, y) in enumerate(cols):
                    if k in idx:
                        continue
                    v = [0]*n
                    v[k] = 1
                    if j is None:
                        v[0] = -1 if (x, y) == (a, b) else 1
                    else:
                        c, d = cols[j]
                        den = a*d-b*c
                        assert abs(den) == 1
                        v[0], v[j] = (c*y-d*x)//den, (b*x-a*y)//den
                    assert all(sum(u*p[i] for u, p in zip(v, cols)) == 0 for i in (0, 1))
                    vec.append(v)
                g = [[Fraction(sum(x*y for x, y in zip(u, v))) for v in vec] for u in vec]
                det = 1
                for i, row in enumerate(g):
                    det *= row[i]
                    for k in range(i+1, len(g)):
                        q = g[k][i]/row[i]
                        g[k] = [x-q*y for x, y in zip(g[k], row)]
                want = n if j is None else sum((x*v-y*u)**2 for i, (x, y) in
                                               enumerate(cols) for u, v in cols[:i])
                assert det == want
                tests += 1
    print("双向展开、饱和核", count, tests)


def integer(x, m):
    a, b = 2, x
    for bit in bin(m)[2:]:
        c = a*b-x
        a, b = (a*a-2, c) if bit == "0" else (c, b*b-2)
    return a


def leak():
    count = 0
    for n in (77, 125, 899, 5459, 10007):
        for m in (2, 3, 6, 36, 216):
            for k in (2, 3, 5, 8):
                buckets = {}
                for x in range(-n//2+1, n):
                    val = integer(x, m)
                    q, y = divmod(val, n)
                    assert ((integer(x % 2**k, m)-n*(q % 2**k)-y) % 2**k) == 0
                    if x > 2 and q >= 2**k:
                        b = q.bit_length()
                        u = buckets.setdefault((b, q >> (b-k)), x)
                        assert (x-u)*m*2**(k-1) <= u
                    count += 1
    print("高低商逐值", count)


if __name__ == "__main__":
    {"grid": grid, "kernel": kernel, "leak": leak}[argv[1]]()
