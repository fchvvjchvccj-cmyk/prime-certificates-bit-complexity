"""第三十九轮。分裂点提升周期整基，支持任意目标模数及分层范数。"""
from collections import Counter
from math import gcd, prod
from secrets import randbits

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly
from race_bands import (Reject, require, ceil, root_up, perfect, factors, progression,
                        small_parameters, kummer, field)
from race_jac_blocks import jacobi_blocks, fold


def prime(r):
    return r >= 2 and list(factors(r)) == [r]


def indices(r):
    require(r > 2 and prime(r))
    ls = list(factors(r-1))
    g = next(i for i in range(2, r) if all(pow(i, (r-1)//l, r) != 1 for l in ls))
    logs, powers, x = [-1]*r, [], 1
    for j in range(r-1):
        powers.append(x)
        logs[x] = j
        x = x*g % r
    return logs, powers


def kernel(logs, t, u, v):
    """小整数统计，负项包含零和纤维的全部 r−1 个点。"""
    r = len(logs)
    cnt = [0]*t
    for x in range(2, r):
        cnt[(u*logs[x]+v*logs[1-x]) % t] += 1
    for j in range(r-1):
        cnt[((u+v)*j+v*logs[-1]) % t] -= 1
    return cnt


def power(a, e, t, ctx):
    v = ctx([1])
    for bit in bin(e)[2:]:
        v = fold(v, v, t)
        if bit == '1':
            v = fold(v, a, t)
    return v


def minus_ct(logs, t, ctx):
    v, u = ctx([1]), 1
    for bit in bin(t)[3:]:
        v = fold(fold(v, v, t), ctx(kernel(logs, t, u, u)), t)
        u *= 2
        if bit == '1':
            v = fold(v, ctx(kernel(logs, t, u, 1)), t)
            u += 1
    return -v


def split_root(r, p):
    require(p > r and (p-1) % r == 0 and prime(p))
    k = (p-1)//r
    return next(w for i in range(2, k+2) if (w := pow(i, k, p)) != 1)


def reverse(v, t, ctx):
    return ctx([int(v[-i % t]) for i in range(t)])


def change(v, ctx):
    return ctx([int(a) for a in v.coeffs()])


class PeriodLift:
    """logs、p、w 由已筛导子和分裂素数建立，不接受证书外报。"""

    def __init__(self, n, logs, t, p, w):
        r = self.r = len(logs)
        self.n, self.t, self.p = n, t, p
        require(n >= 2 and t >= 1 and (r-1) % t == 0 and p > r)
        require(1 < w < p and pow(w, r, p) == 1)
        a, z = [0]*t, 1
        for i in range(1, r):
            z = z*w % p
            a[logs[i] % t] = (a[logs[i] % t]+z) % p
        ring = fmpz_mod_poly_ctx(p)
        g = ring(a)
        corr = [(r-1)//t]*t
        corr[-logs[-1] % t] += 1
        inv = fold(reverse(g, t, ring), ring(corr), t)*pow(r, -1, p)
        require(fold(g, inv, t) == ring([1]))
        mod = p
        while mod <= 2*r*n*n:
            mod *= mod
        self.mod = mod
        self.ctx = ctx = fmpz_mod_poly_ctx(mod)
        target = minus_ct(logs, t, ctx)
        q = p
        require(power(g, t, t, ring) == change(target, ring))
        while q < mod:
            q *= q
            ring = fmpz_mod_poly_ctx(q)
            g, inv = change(g, ring), change(inv, ring)
            err = power(g, t, t, ring)-change(target, ring)
            # 误差已含旧精度，旧逆足以修正本轮根。
            step = fold(err, power(inv, t-1, t, ring), t)*pow(t, -1, q)
            g = g-step
            inv = fold(inv, ring([2])-fold(g, inv, t), t)
        self.g, self.inv = change(g, ctx), change(inv, ctx)
        require(power(self.g, t, t, ctx) == target)
        require(fold(self.g, self.inv, t) == ctx([1]))

    def read(self, a):
        require(len(a) == self.t and all(0 <= x < self.n for x in a))
        return fold(reverse(self.ctx(a), self.t, self.ctx), self.g, self.t)

    def recover(self, a, b):
        x, y = self.read(a), self.read(b)
        v = self.ctx([int(x[i])*int(y[i]) % self.mod for i in range(self.t)])
        raw = fold(v, self.inv, self.t)
        out = [int(raw[-i % self.t]) for i in range(self.t)]
        out = [v if 2*v < self.mod else v-self.mod for v in out]
        require(all(abs(v) <= (self.r-1)*(self.n-1)**2 for v in out))
        return out

    def mul(self, a, b):
        return [x % self.n for x in self.recover(a, b)]

    def pow(self, a, e):
        v = [self.n-1]*self.t
        for bit in bin(e)[2:]:
            v = self.mul(v, v)
            if bit == '1':
                v = self.mul(v, a)
        return v

    def norm(self, a, size):
        require(size > 0 and self.t % size == 0)
        stride = self.t//size
        z, j = a, 1
        for bit in bin(size)[3:]:
            z = self.mul(z, rotate(z, j*stride))
            j *= 2
            if bit == '1':
                z = self.mul(z, rotate(a, j*stride))
                j += 1
        require(all(z[i] == z[i % stride] for i in range(self.t)))
        return z[:stride]


def rotate(a, shift):
    s = shift % len(a)
    return a[-s:]+a[:-s]


def permute(v, unit, r):
    vals = [0]*r
    for i, x in enumerate(v.coeffs()):
        vals[i*unit % r] = int(x)
    return fmpz_poly(vals)


def exact_first(counts, powers, size, cost):
    r = len(counts)
    require(size > 0 and (r-1) % size == 0)
    stride = (r-1)//size
    init = v = fmpz_poly(counts)
    j = 1
    for bit in bin(size)[3:]:
        v = fold(v, permute(v, powers[j*stride], r), r)
        j *= 2
        if bit == '1':
            v = fold(v, permute(init, powers[j*stride], r), r)
            j += 1
    cost['width'] = max(cost['width'], max(int(x).bit_length() for x in v.coeffs()))
    return [int(v[powers[i]])-int(v[0]) for i in range(stride)]


class Tower:
    """首层保留整数，后续可在按累计范数长度确定的模数上逐层压缩。"""

    def __init__(self, n, r, D, stages, p0, bound):
        self.n, self.r, self.D = n, r, D
        self.logs, self.powers = indices(r)
        require(n % r and D >= 2 and (r-1) % D == 0 and stages and min(stages) >= 1)
        w = split_root(r, p0)
        self.first = stages[0]
        self.bound = bound
        length = self.first
        self.extra = []
        for step in stages[1:]:
            t = (r-1)//length
            length *= step
            mod = 1 << (2+length*bound.bit_length())
            self.extra.append((PeriodLift(mod, self.logs, t, p0, w), step))
        require((r-1) % (length*D) == 0)
        t = (r-1)//length
        self.middle = PeriodLift(n, self.logs, t, p0, w)
        self.last = self.middle if D == t else PeriodLift(n, self.logs, D, p0, w)
        self.cost = Counter()

    def norm(self, counts):
        v = exact_first(counts, self.powers, self.first, self.cost)
        for ring, step in self.extra:
            v = ring.norm([x % ring.n for x in v], step)
            v = [x if x*2 < ring.n else x-ring.n for x in v]
        return self.middle.norm([x % self.n for x in v], self.middle.t//self.D)

    def top(self, p):
        require(p <= self.bound and self.n % p and p % self.r == 1)
        v = self.norm(jacobi_blocks(p, self.r)[1])
        return self.last.pow(v, self.n) == rotate(v, self.logs[self.n % self.r])


def bands(b):
    w = (2*b-1).bit_length()
    j = root_up(root_up(b))
    while 2*j < b:
        y = ceil(b**3*w**200, j*j)
        t = int(fmpz(y).root(10))//w**5
        yield j, ceil(b*w**4, j), y, t, y*y*w**64
        j *= 2


def choose_tags(n, r, tags, lower, cap):
    require(r % 4 == 3 and prime(r) and n % r)
    ls, rem, sq = [], r-1, 1
    for l in factors(r-1):
        exp = 0
        while rem % l == 0:
            rem //= l
            exp += 1
        sq *= l**(exp//2)
        if exp == 1 and l != 2:
            ls.append(l)
    require(sq <= cap and len(tags) == len(set(tags)) == 5 and set(tags) <= set(ls))
    v = n % r
    good = {l for l in ls if pow(v, (r-1)//l, r) != 1}
    require(prod(good) >= lower)
    m = prod(good-set(tags))
    unused = []
    for l in tags:
        if m < lower and l in good:
            m *= l
        else:
            unused.append(l)
    require(m >= lower and len(unused) >= 2)
    h = (r-1)//(2*m)
    F = prod(unused[:2])
    require(h % 2 and gcd(h, m) == 1 and h % F == 0)
    z = pow(v, h, r)
    require(pow(z, m, r) in (1, r-1))
    require(all(pow(z, m//l, r) not in (1, r-1) for l in factors(m)))
    return m, F


def select(n, row, r):
    j, lower, y, t, x = row
    b = n.bit_length()
    w = (2*b-1).bit_length()
    require(y <= 2*r <= 2*y and t**3 >= lower and n > x)
    tags = [l for l in factors(r-1) if t <= l <= 2*t and l > 2 and (r-1) % (l*l)]
    m, F = choose_tags(n, r, tags[:5], lower, w**12)
    require(m <= max(y//t**5, 2*t*lower))
    count = w**4*(1+root_up(ceil(j*b, m)))
    s = min(m*count, m*j//(2*x.bit_length()))
    L = 1+root_up(8*m*j*b)
    require(2 <= s and m+s*x.bit_length() < m*j and s-1 > 9*m*r.bit_length()+L)
    ps = []
    for p in progression(x, r):
        require(n % p)
        ps.append(p)
        if len(ps) == count:
            break
    require(len(ps) == count)
    return 2*m, F, ps


def plan(n, many=False):
    require(type(n) is int and n >= 5 and n % 2 == 1)
    b = n.bit_length()
    if many:
        from race_lift_many import bands as many_bands
        rows = list(many_bands(b))
    else:
        rows = list(bands(b))
    require(rows and all(n > row[-1] for row in rows))
    k, e = small_parameters(b, rows[0][0])
    require(n > k+1)
    return k, e, rows


def verify(n, cert, *, many=False):
    try:
        k, e, rows = plan(n, many)
        b = n.bit_length()
        require(type(cert) is str and len(cert) == 2*k*b+sum(row[2].bit_length() for row in rows))
        require(not set(cert)-set('01') and not perfect(n, Counter()))
        digits = [int(cert[i:i+b], 2) for i in range(0, 2*k*b, b)]
        kummer(n, k, e, rows[0][0], digits, Counter())
        pos = 2*k*b
        for row in rows:
            width = row[2].bit_length()
            r = int(cert[pos:pos+width], 2)
            pos += width
            if many:
                from race_lift_many import select as many_select, check_tops
                require(check_tops(n, r, many_select(n, row, r), row[-1]))
            else:
                D, F, ps = select(n, row, r)
                K = Tower(n, r, D, [F], ps[0], row[-1])
                for p in ps:
                    require(K.top(p))
        return True
    except (Reject, ValueError):
        return False


def attempt(n, draw=randbits, *, many=False):
    try:
        k, _, rows = plan(n, many)
        if many:
            from race_lift_many import select as pick
            trials = rows[0][3]
        else:
            pick = select
            trials = (2*n.bit_length()-1).bit_length()**8
        b = n.bit_length()
        word = draw(2*k*b+2)
        cert = []
        for _ in range(2*k):
            word, a = divmod(word, n)
            cert.append(field(a, b))
        for row in rows:
            width = row[2].bit_length()
            for _ in range(trials):
                r = draw(width)
                try:
                    pick(n, row, r)
                except Reject:
                    continue
                cert.append(field(r, width))
                break
            else:
                return None
        result = ''.join(cert)
        if verify(n, result, many=many):
            return result
    except Reject:
        pass
    return None
