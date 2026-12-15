"""第三十八轮。公开选档与导子检查，有限版用直接幂投影复核换基。"""
from collections import Counter
from math import gcd, isqrt, prod
from secrets import randbits
from typing import NamedTuple

from flint import fmpz, fmpz_mod_poly_ctx
from race_bands import factors, progression, field
from race_jac import ceil, perfect, root_up, require, Reject
from race_jac_blocks import (PeriodTrace, act, invert_poly, jacobi_blocks,
                             norm_by_doubling)
from race_period import kummer, small_parameters


def root(b, u, v, up=False):
    """只用整数计算 b 的有理幂。"""
    g = gcd(u, v)
    t = fmpz(b)**(u//g)
    lo = t.root(v//g)
    return int(lo) + int(up and lo**(v//g) != t)


class Window(NamedTuple):
    start: int
    stop: int
    y: int
    x: int
    p: int
    count: int
    low: int
    high: int
    rest: int


def windows(b, level):
    w = (2*b-1).bit_length()

    def make(j, stop, y, p, k, low, high, rest):
        return Window(j, stop, y, y*y*w**20, p, k, low, high, rest)

    if level == 0:
        c = root(b, 61, 100, True)
        yield make(root(b, 21, 100, True), c, root(b, 8, 5), root(b, 41, 100, True),
                   2, root(b, 795, 1000, True), root(b, 799, 1000), root(b, 1, 100))
        yield make(c, ceil(b, 2), root(b, 6, 5), root(b, 81, 100, True),
                   3, root(b, 395, 1000, True), root(b, 399, 1000), root(b, 15, 1000))
        return
    require(level >= 2)
    for i in range(1, level):
        j = level-i
        k = level//j+1
        p = root(b, i+1, level, True)
        yield make(root(b, i, level, True), min(p, ceil(b, 2)),
                   root(b, 8*k*j+1, 8*level), p, k,
                   root(b, 16*k*j+1, 16*k*level, True),
                   root(b, 32*k*j+3, 32*k*level), root(b, 1, 16*level))


def gates(b, row, r, m, d):
    require(d > 0 and m % d == 0)
    j, width = row.start, row.x.bit_length()
    while j < row.stop:
        s = min(m*row.p, m*j//(2*width))
        L = m//d+root_up(ceil(8*m*m*j*b, d))
        if not (2 <= s <= m*row.p and m+s*width < m*j
                and s-1 > 9*m*r.bit_length()+L):
            return False
        j *= 2
    return True


def labels(row, r, w):
    require(3 <= r and row.y <= 2*r <= 2*row.y and r % 2 and list(factors(r)) == [r])
    two = (r-1) & -(r-1)
    require(two <= w**4)
    ls = [l for l in factors(r-1) if row.low <= l <= row.high and l > 2]
    require(len(ls) >= row.count and all((r-1) % (l*l) for l in ls))
    ls = ls[:row.count]
    require((r-1)//prod(ls) <= row.rest)
    return two, ls


def project(x, r, two, ls):
    require(0 < x < r)
    l = next((l for l in ls if pow(x, (r-1)//l, r) != 1), None)
    require(l is not None)
    m, h = two*l//2, (r-1)//(two*l)
    require(h % 2 and h % l and 2*m*h == r-1)
    z, d = pow(x, h, r), m
    for p in (2, l):
        while d % p == 0 and pow(z, d//p, r) in (1, r-1):
            d //= p
    require(d % l == 0 and pow(z, d, r) in (1, r-1))
    return h, m, d


def eligible(n, row, r):
    b = n.bit_length()
    two, ls = labels(row, r, (2*b-1).bit_length())
    h, m, d = project(n % r, r, two, ls)
    require(2*m*(2*r).bit_length() < b and gates(b, row, r, m, d))
    return h


def dense(n, row):
    """只数导子，达到公开下限即停。此处绝不逐个筛辅助素数。"""
    w = (2*n.bit_length()-1).bit_length()
    need = ceil(row.y, w*w)
    for r in range((row.y//2) | 1, row.y+1, 2):
        try:
            eligible(n, row, r)
        except Reject:
            continue
        need -= 1
        if not need:
            return True
    return False


def choose(n, pair):
    b = n.bit_length()
    w = (2*b-1).bit_length()
    for level in ([0] if pair else range(isqrt(w), 1, -1)):
        rows = list(windows(b, level))
        if any(t.start < 3 or t.start >= t.stop or t.low > t.high or
               t.rest < 2 or n <= t.x or not gates(b, t, t.y, t.low, t.low) for t in rows):
            continue
        if pair or all(dense(n, t) for t in rows):
            k, e = small_parameters(b, rows[0].start)
            require(n > k+1)
            return k, e, rows
    raise Reject()


def select(n, row, r):
    h = eligible(n, row, r)
    ps = []
    for p in progression(row.x, r):
        ps.append(p)
        if len(ps) == row.p:
            break
    require(len(ps) == row.p and all(n % p for p in ps))
    return h, ps


def unit_grid(n, length):
    require(1 <= length <= n)
    require(all(gcd(i, n) == 1 for i in range(1, length)))


def trace_vector(v, r, h, n):
    """按循环数组读全域迹，包含常数项并除以子群阶。"""
    require(gcd(n, h) == 1)
    inv = pow(h, -1, n)
    total = sum(int(x) for x in v.coeffs())
    return [((r*int(v[-i % r])-total)*inv) % n for i in range(r-1)]


class TracePeriod:
    """有限对照逐次计算投影，未把 FLINT 的内部算法当作快速渐近实现。"""

    def __init__(self, n, r, h):
        require(h > 0 and h % 2 and (r-1) % (2*h) == 0 and gcd(n, r*h) == 1)
        self.n, self.r, self.h, self.D = n, r, h, (r-1)//h
        self.ctx = ctx = fmpz_mod_poly_ctx(n)
        H = [i for i in range(1, r) if pow(i, h, r) == 1]
        ls = list(factors(h))
        self.gen = next(i for i in H if all(pow(i, h//l, r) != 1 for l in ls))
        self.phi = ctx([1]*r)
        self.eta = ctx([int(pow(i, h, r) == 1) for i in range(r)]) % self.phi
        unit_grid(n, self.D+1)
        traces = self.project(ctx([1]))
        if h == 1:
            traces.append(-1 % n)
        coeff = [1]
        for i in range(1, self.D+1):
            v = sum(coeff[j]*traces[i-j] for j in range(i))
            coeff.append(-v*pow(i, -1, n) % n)
        self.f = ctx(coeff[::-1])
        require(not self.f.compose_mod(self.eta, self.phi))
        self.dual = invert_poly(self.f.derivative(), self.f, n, ctx)
        require(self.dual*self.f.derivative() % self.f == ctx([1]))

    def project(self, v):
        a, out = self.ctx([1]), []
        t = trace_vector(v, self.r, self.h, self.n)
        for _ in range(min(self.D+1, self.r-1)):
            out.append(sum(x*int(y) for x, y in zip(t, a.coeffs())) % self.n)
            a = a*self.eta % self.phi
        return out

    def convert(self, v):
        moments = self.project(v)[:self.D]
        g = (self.f*self.ctx(moments[::-1])).right_shift(self.D)
        out = (g*self.dual) % self.f
        require(out.compose_mod(self.eta, self.phi) == v % self.phi)
        return out

    def top(self, p):
        v = norm_by_doubling(self.ctx(jacobi_blocks(p, self.r)[1]), self.gen,
                             self.h, self.r, self.ctx)
        target = act(v, self.n % self.r, self.r, self.ctx)
        return self.convert(v).pow_mod(self.n, self.f) == self.convert(target)


def verify(n, cert, *, pair=False):
    """模式由调用者公开固定，证书不能切换模式。"""
    if type(n) is not int or n < 5 or n % 2 == 0 or type(cert) is not str:
        return False
    try:
        b = n.bit_length()
        cost = Counter()
        require(not perfect(n, cost))
        k, e, rows = choose(n, pair)
        widths = [b]*(2*k)+[row.y.bit_length() for row in rows]
        require(len(cert) == sum(widths) and not set(cert)-set("01"))
        pos, fields = 0, []
        for width in widths:
            fields.append(int(cert[pos:pos+width], 2))
            pos += width
        kummer(n, k, e, rows[0].start, fields[:2*k], cost)
        for row, r in zip(rows, fields[2*k:]):
            h, ps = select(n, row, r)
            if pair:
                K = PeriodTrace(n, r, h)
            else:
                unit_grid(n, grid_size(r-1))
                K = TracePeriod(n, r, h)
            for p in ps:
                require(K.top(p))
        return True
    except (Reject, ValueError):
        return False


def grid_size(d):
    u = 1 << root_up(d.bit_length())
    c = ceil((d-1).bit_length(), u.bit_length()-1)
    return (d-1)*c*(u-1)+1


def attempt(n, *, pair=False, draw=randbits):
    if type(n) is not int or n < 5 or n % 2 == 0:
        return None
    try:
        b = n.bit_length()
        k, _, rows = choose(n, pair)
        word = draw(2*k*b+2)
        cert = []
        for _ in range(2*k):
            word, a = divmod(word, n)
            cert.append(field(a, b))
        for row in rows:
            width = row.y.bit_length()
            for _ in range((2*b-1).bit_length()**4):
                r = draw(width)
                try:
                    select(n, row, r)
                except Reject:
                    continue
                cert.append(field(r, width))
                break
            else:
                return None
        result = ''.join(cert)
        if verify(n, result, pair=pair):
            return result
    except Reject:
        pass
    return None
