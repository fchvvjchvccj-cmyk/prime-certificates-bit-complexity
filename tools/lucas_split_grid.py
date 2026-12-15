"""非等宽列循环。整模读数只用于旁路检查，不反馈到下一次乘法。"""
from math import prod
from random import Random
from sys import argv

from lucas_ray_math import dickson as D


def vector(z, bases):
    a = []
    for b in bases:
        z, x = divmod(z, b)
        a.append(x)
    return a, z


class Grid:
    def __init__(self, u, v, r, g):
        self.h = 2**u*3**v
        self.n = self.h**4+self.h**2-1
        self.p = p = 4*r
        self.w = w = [2**((i*u+r-1)//r)*3**((i*v+r-1)//r) for i in range(2*p+1)]
        self.b = [w[i+1]//w[i] for i in range(p)]
        # 所有右列共享低部进位制。额外的最高数字只在首次扫描用到。
        self.rad = []
        a, c = u//r, v//r
        while a or c:
            i, k = min(a, g), min(c, g)
            self.rad.append(2**i*3**k)
            a -= i
            c -= k
        self.low = prod(self.rad)
        assert all(b % self.low == 0 and b <= 6*self.low for b in self.b)
        self.beta = max([6]+self.rad)
        self.cap = 46*p*self.beta
        assert min(self.b) >= 2*self.cap+2
        self.mix = []
        mass = [0]*p
        for i in range(p):
            for j in range(p):
                k = i+j
                e = w[i]*w[j]//w[k]
                assert e in (1, 2, 3, 6) and w[i]*w[j] == e*w[k]
                if u == v:
                    assert e in (1, 6)
                assert e*self.b[i] == (w[i+1]*w[j]//w[k+1])*self.b[k % p]
                if k < p:
                    terms = [(k, 1)]
                elif k < 3*p//2:
                    terms = [(k-p, 1), (k-p//2, -1)]
                else:
                    terms = [(k-3*p//2, -1), (k-p, 2)]
                assert (w[i]*w[j]-sum(e*t*w[h] for h, t in terms)) % self.n == 0
                for h, t in terms:
                    self.mix.append((i, j, h, e*t))
                    mass[h] += abs(t)
                    assert self.b[h] == self.b[k % p]
        assert mass == [3*p//2-1-u if u < p//2 else 7*p//2-2-2*u for u in range(p)]
        assert mass[p//2-1]+mass[-1] == 5*p//2
        self.mass = mass
        self.peak = self.top = self.negative = self.steps = self.jobs = 0

    def split(self, x):
        a, q = vector(x % self.n, self.b)
        assert q in (0, 1)
        a[0] += q
        a[self.p//2] -= q
        return a

    def value(self, a):
        return sum(x*w for x, w in zip(a, self.w)) % self.n

    def standard(self, a):
        # 保留 H^4 位。试商也传完整链，最末一列不截断。
        for t in (1, 0, -1):
            out, c = [], 0
            for i, (x, b) in enumerate(zip(a, self.b)):
                v = x+c+t*((i == 0)-(i == self.p//2))
                c, r = divmod(v, b)
                out.append(r)
            if c >= t:
                out.append(c-t)
                assert out[-1] in (0, 1)
                assert sum(x*w for x, w in zip(out, self.w)) == self.value(a)
                return out
        raise AssertionError("试商范围")

    def check(self, a):
        assert all(-self.cap <= z < b+self.cap for z, b in zip(a, self.b))

    def batch(self, jobs, right):
        # 公用右列。同一数字只拆一次，不对右操作数进行全局规范化。
        self.check(right)
        left, additive, truth = [], [], []
        for a, sub, t in jobs:
            self.check(a)
            self.check(t)
            v = a[:]
            v[0] -= sub
            assert all(2*abs(x) <= 3*b for x, b in zip(v, self.b))
            left.append(v)
            additive.append(t)
            truth.append((self.value(v)*self.value(right)-self.value(t)) % self.n)
        acc = [[0]*self.p for _ in jobs]
        ds = [vector(abs(y), self.rad) for y in right]
        for pos in reversed(range(len(self.rad)+1)):
            top = pos == len(self.rad)
            beta = 6 if top else self.rad[pos]
            d = [(q if top else a[pos])*(-1 if y < 0 else 1)
                 for (a, q), y in zip(ds, right)]
            assert all(abs(y) < 2*beta for y in d)
            self.negative += sum(v < 0 for v in d)
            for k, (old, x, t) in enumerate(zip(acc, left, additive)):
                z = [beta*y-(v if not pos else 0) for y, v in zip(old, t)]
                for i, j, h, e in self.mix:
                    z[h] += e*x[i]*d[j]
                q, out = [], []
                for i, (y, b) in enumerate(zip(z, self.b)):
                    c, r = divmod(y, b)
                    assert abs(c) <= (18*self.mass[i]+2)*self.beta
                    q.append(c)
                    out.append(r)
                self.top += int(q[-1] != 0)
                c = [q[-1]]+q[:-1]
                c[self.p//2] -= q[-1]
                self.peak = max(self.peak, *map(abs, c))
                assert self.peak <= self.cap
                acc[k] = [u+v for u, v in zip(out, c)]
                self.check(acc[k])
                self.steps += 1
        self.jobs += len(jobs)
        assert list(map(self.value, acc)) == truth
        return acc

    def report(self):
        return self.jobs, self.steps, self.peak, self.cap, self.top, self.negative


def grid():
    rng = Random(42)
    for u, v, r, g in ((8, 8, 1, 4), (25, 25, 2, 6), (74, 74, 7, 4),
                       (113, 113, 11, 4), (315, 315, 24, 6), (601, 571, 32, 6),
                       (276, 290, 12, 8), (286, 324, 12, 8), (324, 343, 12, 8)):
        op = Grid(u, v, r, g)
        p, cap = op.p, op.cap
        cases = [[-cap]*p, [b-1+cap for b in op.b],
                 [-cap if i % 2 else b for i, b in enumerate(op.b)]]
        cases += [op.split(x) for x in (0, 1, op.n-1, op.h**4, op.h**4-1)]
        cases += [[rng.randrange(-cap, b+cap) for b in op.b] for _ in range(12)]
        for a, b in zip(cases, cases[1:]+cases[:1]):
            op.standard(a)
            for x in op.batch([(a, 3, a), (b, 0, op.split(2)), (a, 0, op.split(3))], b):
                op.standard(x)
        assert op.negative and op.top
        print("端点与负数", u, v, p, *op.report(), flush=True)


def weak():
    for u, v, r, g in ((8, 8, 1, 4), (31, 31, 3, 4), (100, 100, 9, 4),
                       (276, 290, 3, 12), (286, 324, 3, 12), (324, 343, 3, 12)):
        op = Grid(u, v, r, g)
        h, n = op.h, op.n
        t = -pow(13, -1, n) % n
        a, b, two, zero = map(op.split, (t, t*t-2, 2, 0))
        seed = a[:]
        for digit in bin((h**3+h) >> u)[3:]:
            if digit == "1":
                a, b = op.batch([(a, 0, seed), (b, 0, two)], b)
            else:
                a, b = op.batch([(a, 0, two), (b, 0, seed)], a)
        for _ in range(u):
            a, = op.batch([(a, 0, two)], a)
        w = op.value(a)
        assert D(t, h**3+h, n) == w
        for _ in range(v-1):
            x, = op.batch([(a, 0, zero)], a)
            a, = op.batch([(x, 3, zero)], a)
        for _ in range(u-1):
            a, = op.batch([(a, 0, two)], a)
        op.standard(a)
        assert op.value(a) == D(w, h//6, n)
        if u != v or u == 8:
            assert op.value(a) == 1
        print("连续不规范", n.bit_length(), r, w % 10**10, op.value(a) == 1,
              *op.report(), flush=True)


if __name__ == "__main__":
    {"grid": grid, "weak": weak}[argv[1]]()
