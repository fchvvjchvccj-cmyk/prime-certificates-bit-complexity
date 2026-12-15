"""第三十七轮分档对照。矩阵后端只测等式，快速位上界见报告。"""
from collections import Counter
from math import gcd, isqrt
from secrets import randbits
from typing import NamedTuple

from flint import fmpz_mat, fmpz_mod_poly_ctx
from race_jac import Reject, require, perfect, ceil, primes, root_up
from race_split import signed_order
from race_period import kummer, covers, small_parameters
from race_jac_blocks import (PeriodTrace, act, invert_poly, jacobi_blocks,
                             norm_by_doubling)


class Band(NamedTuple):
    J: int
    lower: int
    Y: int
    X: int
    T: int
    count: int


def bands(b):
    w = (2*b-1).bit_length()
    j = root_up(b)*w**18
    while 2*j < b:
        y = ceil(b**3*w**12, j*j)
        yield Band(j, ceil(b, j)*w**4, y, y*y*w**20, isqrt(y)//w**10, j)
        j *= 2


def gate(b, row, r, m, d):
    j, width = row.J, row.X.bit_length()
    s = m*j//(2*width)
    L = m//d + root_up(ceil(8*m*m*j*b, d))
    return (m % d == 0 and 2 <= s <= m*row.count and m+s*width < m*j
            and s-1 > 9*m*r.bit_length()+L)


def progression(x, r):
    """仅筛等差数列，素数本身不标掉。"""
    lo, hi = max(1, ceil(x-2, 2*r)), (x-1)//r
    if hi < lo:
        return
    alive = bytearray([1])*(hi-lo+1)
    for l in primes(isqrt(x)):
        if l == r:
            continue
        start = max(lo, ceil(l*l-1, r))
        start += (-pow(r, -1, l)-start) % l
        for j in range(start, hi+1, l):
            alive[j-lo] = 0
    for i, ok in enumerate(alive):
        if ok:
            yield 1+(i+lo)*r


def factors(x):
    for l in primes(isqrt(x)):
        if x % l == 0:
            yield l
            while x % l == 0:
                x //= l
    if x > 1:
        yield x


def select(n, row, r, finite=False):
    b = n.bit_length()
    require(row.Y <= 2*r <= 2*row.Y and r % 4 == 3 and n % r and n > row.X)
    require(list(factors(r)) == [r])
    t = next((l for l in factors(r-1) if row.T <= l <= 2*row.T
              and l >= row.lower and l > 2 and (r-1) % (l*l)), None)
    require(t is not None)
    order = signed_order(n % r, r)[0]
    require(order >= row.lower)
    h = t if order % t else (r-1)//(2*t)
    m = (r-1)//(2*h)
    d = signed_order(pow(n, h, r), r)[0]
    require(d >= row.lower and m % d == 0)
    if not finite:
        require(2*m*(2*r).bit_length() < b and gate(b, row, r, m, d))
    ps = []
    for p in progression(row.X, r):
        require(n % p != 0)
        ps.append(p)
        if len(ps) == row.count:
            break
    require(len(ps) == row.count)
    if finite:
        require(covers(b, row.J, m, d, r, h, ps))
    return h, ps


def table(r, h):
    H = [a for a in range(1, r) if pow(a, h, r) == 1]
    ls = list(factors(h))
    gen = next(g for g in H if all(pow(g, h//l, r) != 1 for l in ls))
    slot, reps = [-1]*r, []
    for i in range(1, r):
        if slot[i] < 0:
            for a in H:
                slot[a*i % r] = len(reps)
            reps.append(i)
    D = len(reps)
    require(D*h == r-1 and len(H) == h)
    mat = []
    for c in reps:
        row = [0]*D
        for a in H:
            if c != a:
                row[slot[(c-a) % r]] += 1
        row[slot[-1]] -= h
        mat.append(row)
    return reps, gen, mat


def krylov(mat, n):
    D = len(mat)

    def product(x, y):
        z = x*y
        return fmpz_mat([[int(a) % n for a in row] for row in z.tolist()])

    power, block = fmpz_mat(mat), fmpz_mat([[n-1]]*D)
    while block.ncols() <= D:
        right = product(power, block)
        block = fmpz_mat([x+y for x, y in zip(block.tolist(), right.tolist())])
        if block.ncols() <= D:
            power = product(power, power)
    return [[int(a) for a in row] for row in block.transpose().tolist()[:D+1]]


class FastPeriod(PeriodTrace):
    """复用迹配对与回代，替换建列和子群生成元搜索。"""

    def __init__(self, n, r, h):
        require(gcd(n, r) == 1 and h > 0 and h % 2 and (r-1) % (2*h) == 0)
        self.n, self.r, self.h, self.D = n, r, h, (r-1)//h
        self.ctx = ctx = fmpz_mod_poly_ctx(n)
        self.reps, self.gen, mat = table(r, h)
        self.cols = krylov(mat, n)
        traces = [-sum(col) % n for col in self.cols]
        coeff = [1]
        for i in range(1, self.D+1):
            require(gcd(i, n) == 1)
            s = sum(coeff[j]*traces[i-j] for j in range(i))
            coeff.append(-s*pow(i, -1, n) % n)
        self.f = ctx(coeff[::-1])
        require(not any(self.evaluate(self.f)))
        self.dual = invert_poly(self.f.derivative(), self.f, n, ctx)
        require(self.dual*self.f.derivative() % self.f == ctx([1]))

    def top(self, p):
        ctx, r = self.ctx, self.r
        raw = ctx(jacobi_blocks(p, r)[1])
        v = norm_by_doubling(raw, self.gen, self.h, r, ctx)
        lhs = self.convert(v).pow_mod(self.n, self.f)
        return lhs == self.convert(act(v, self.n % r, r, ctx))


def plan(n, finite):
    require(type(n) is int and n >= 5 and n % 2)
    b = n.bit_length()
    if finite:
        # 仅限独立回归，调用方固定，证书里没有入口选择位。
        require(b == 131)
        return 1, 10010, [Band(63, 30, 400, 1_000_000, 30, 150)]
    rows = list(bands(b))
    require(rows and all(row.T >= row.lower for row in rows))
    k, e = small_parameters(b, rows[0].J)
    require(n > k+1)
    return k, e, rows


def field(a, width):
    return format(a, '0%db' % width)


def _verify(n, cert, finite, cost):
    try:
        k, e, rows = plan(n, finite)
        b = n.bit_length()
        widths = [b]*(2*k)+[row.Y.bit_length() for row in rows]
        require(type(cert) is str and len(cert) == sum(widths) and not set(cert)-set('01'))
        require(not perfect(n, cost))
        pos, data = 0, []
        for width in widths:
            data.append(int(cert[pos:pos+width], 2))
            pos += width
        selected = [select(n, row, r, finite) for row, r in zip(rows, data[2*k:])]
        kummer(n, k, e, rows[0].J, data[:2*k], cost)
        for r, (h, ps) in zip(data[2*k:], selected):
            K = FastPeriod(n, r, h)
            for p in ps:
                cost["tops"] += 1
                require(K.top(p))
        return True
    except (Reject, ValueError):
        return False


def verify(n, cert):
    return _verify(n, cert, False, Counter())


def _attempt(n, draw, finite, cost):
    try:
        k, _, rows = plan(n, finite)
        b = n.bit_length()
        word = draw(2*k*b+2)
        coeff = []
        for _ in range(2*k):
            word, a = divmod(word, n)
            coeff.append(field(a, b))
        for row in rows:
            width = row.Y.bit_length()
            for _ in range((2*b-1).bit_length()**4):
                cost["draws"] += 1
                r = draw(width)
                try:
                    select(n, row, r, finite)
                except Reject:
                    continue
                coeff.append(field(r, width))
                break
            else:
                return None
        cert = ''.join(coeff)
        if _verify(n, cert, finite, cost):
            return cert
    except Reject:
        pass
    return None


def attempt(n):
    """一次独立尝试，失败不宣称合数。"""
    return _attempt(n, randbits, False, Counter())
