"""双模带权循环。主路只交付各自的余数，短路单独计算，整模旁路不参与重构。"""
from math import gcd, isqrt
from random import Random
from sys import argv

from lucas_ray_math import dickson as D
from lucas_span_check import field
from lucas_split_twist import fold


def center(x, m):
    return (x+m//2) % m-m//2


def ceil(x, y):
    return (x+y-1)//y


def small_product(x, y, z, p, mod, table):
    # 按各自模数缩小输入。表只用于整模实验，逐位排程不保存平方规模的表。
    a, b = ([v % mod for v in row] for row in (x, y))
    raw = [0]*(2*p-1)
    for i, l in enumerate(a):
        for k, h in enumerate(b):
            raw[i+k] = (raw[i+k]+l*h*table[i][k]) % mod
    return [(u-v) % mod for u, v in zip(fold(raw, p), z)]


def turn(v, d, t, sign):
    # B+1 的端点 B 必须可以出现。先约到整段再做带符号移位。
    b = 6**d
    mod = b-sign
    q, t = divmod(t, d)
    high, low = divmod(v % mod, 6**(d-t))
    return (sign**(q % 2)*(low*6**t+sign*high)) % mod


class Dual:
    def __init__(self, j, r, v=None, cyclic=True):
        self.p = p = 4*r
        self.r, self.j = r, j
        self.v = v = j if v is None else v
        self.d = d = ceil(j, r)
        self.b = b = 2**d*3**ceil(v, r)
        self.w = (p-1).bit_length()+16
        self.m = 1 << self.w
        self.h = h = 2**j*3**v
        self.n = h**4+h*h-1
        assert b >= p*2**18
        self.cyclic = cyclic and j == v and gcd(r, 2*d) == 1
        self.weight = [2**ceil(i*j, r)*3**ceil(i*v, r) for i in range(p+1)]
        self.bases = [y//x for x, y in zip(self.weight, self.weight[1:])]
        self.coef = [b//x for x in self.bases]
        self.table = [[(2 if (-(i*j) % r)+(-(k*j) % r) >= r else 1)*
                       (3 if (-(i*v) % r)+(-(k*v) % r) >= r else 1)
                       for k in range(p)] for i in range(p)]
        assert self.coef == self.table[1]
        if self.cyclic:
            inv = pow(r, -1, 2*d)
            self.shift = [(-i*j % r)*inv % (2*d) for i in range(p)]
            assert all(6**((self.shift[i]+self.shift[k]-self.shift[(i+k) % p]) % (2*d))
                       == self.table[i][k] for i in range(p) for k in range(p))
        self.zero = [0]*p
        self.jobs = self.rotations = self.peak = self.nonzero = self.moves = 0

    def split(self, x):
        x %= self.n
        out = []
        for b in self.bases:
            x, v = divmod(x, b)
            out.append(v)
        out[0] += x
        out[self.p//2] -= x
        return out

    def read(self, x):
        return sum(u*v for u, v in zip(x, self.weight)) % self.n

    def normalize(self, x):
        # 试商保留整个 H^4 顶位。负输入使用欧氏地板商。
        lo, hi = -194, 194
        while lo <= hi:
            t = (lo+hi)//2
            c = 0
            out = []
            for i, (a, b) in enumerate(zip(x, self.bases)):
                c, v = divmod(a+c+t*((i == 0)-(i == self.p//2)), b)
                out.append(v)
            if c >= t:
                lo, keep = t+1, out+[c-t]
            else:
                hi = t-1
        assert -194 < hi < 194 and keep[-1] in (0, 1)
        ans = sum(u*v for u, v in zip(keep, self.weight))
        assert ans == self.read(x)
        return ans

    def S(self, x):
        y = [u*v for u, v in zip(self.coef, x)]
        y = [y[-1]]+y[:-1]
        y[self.p//2] -= y[0]
        return y

    def lane(self, x, y, z, sign):
        mod, p = self.b-sign, self.p
        if not self.cyclic:
            return small_product(x, y, z, p, mod, self.table)
        # 每路只对扭转后的模数代表作段装箱。立即在该通道约化。
        size = ceil((p*mod**2).bit_length(), 8)
        def packed(row):
            self.rotations += p
            return int.from_bytes(b"".join(turn(a, self.d, t, sign).to_bytes(size, "little")
                                          for a, t in zip(row, self.shift)), "little")
        a = packed(x)
        out = (a*(a if x is y else packed(y))).to_bytes((2*p-1)*size, "little")
        raw = [int.from_bytes(out[i:i+size], "little") % mod for i in range(0, len(out), size)]
        self.rotations += p
        return [(turn(a, self.d, -t, sign)-c) % mod
                for a, t, c in zip(fold(raw, p), self.shift, z)]

    def step(self, x, y, z, compare=False):
        p, b, m = self.p, self.b, self.m
        assert max(map(abs, x+y+z)) <= 32*b
        low = small_product(x, y, z, p, m, self.table)
        aux = []
        for sign in (1, -1):
            v = self.lane(x, y, z, sign)
            if self.cyclic and compare:
                assert v == small_product(x, y, z, p, b-sign, self.table)
            aux.append([(a+(b-sign)*(a & 1))//2 for a in v])
        u, w = aux
        if b % m:
            inv = pow(b*b-1, -1, m)
            c = [center(((v-(b+1)*(a % m)-(1-b)*(d % m)) % m)*inv, m)
                 for v, a, d in zip(low, u, w)]
        else:
            c = [center(a % m+d % m-v, m) for v, a, d in zip(low, u, w)]
        peak = max(map(abs, c))
        assert peak <= 16384*p
        dif = self.S([a-d for a, d in zip(u, w)])
        cc = self.S(self.S(c))
        ans = [a+d+h+l-t for a, d, h, l, t in zip(u, w, dif, cc, c)]
        assert max(map(abs, ans)) <= 24*b
        assert self.read(ans) == (self.read(x)*self.read(y)-self.read(z)) % self.n
        self.peak = max(self.peak, peak)
        self.nonzero += sum(t != 0 for t in c)
        self.jobs += 1
        # 规定的双向完整交付模型。各路把自己的半余数发给对面，短路取两路低位并回传。
        self.moves += p*((b-2).bit_length()+b.bit_length()+4*self.w)
        return ans

    def report(self):
        return self.jobs, self.nonzero, self.peak, self.rotations, self.moves


def edge():
    rng = Random(4300)
    for j, r in ((8, 1), (24, 2), (44, 3), (98, 7), (101, 7), (211, 11),
                 (270, 13), (571, 29)):
        op = Dual(j, r)
        p, b = op.p, op.b
        seq = [[32*b]*p, [-32*b]*p, [(-1)**i*32*b for i in range(p)]]
        seq += [op.split(x) for x in (0, 1, 2, 3, b-1, b, b+1, op.n-1, op.h**4)]
        seq += [[rng.randint(-32*b, 32*b) for i in range(p)] for _ in range(10)]
        for x, y in zip(seq, reversed(seq)):
            op.normalize(x)
            assert op.read(op.S(x)) == b*op.read(x) % op.n
            assert max(map(abs, op.S(x))) <= 12*max(map(abs, x))
            for a in (x, y):
                w = op.step(x, a, y, True)
                op.normalize(w)
        assert op.nonzero
        print("边界", j, r, op.d, op.w, op.cyclic, *op.report(), flush=True)
    for d in range(1, 10):
        b = 6**d
        for sign in (1, -1):
            q = b-sign
            for t in range(-2*d, 2*d+1):
                for x in (-q, -1, 0, 1, q-2, q-1, b):
                    assert turn(x, d, t, sign) == x*pow(6, t, q) % q
    b = 6**8
    # 未满足整除条件时，错误地用简单低位公式。
    m = 1 << 18
    for v in (1, 2, -2, b, b*b):
        a, d = (v*pow(2, -1, q) % q for q in (b-1, b+1))
        c = (v-(b+1)*a-(1-b)*d)//(b*b-1)
        wrong = center(a+d-v, m)
        if c != wrong:
            print("低位反例", b, v, a, d, c, wrong)
            break
    else:
        raise AssertionError("缺少短模反例")


def growth():
    for j, r in ((8, 1), (672, 29), (2003, 71), (4097, 127)):
        op = Dual(j, r)
        assert op.cyclic and (j == 8 or (r > op.d >= op.w and op.b >= 2**20*op.p))
        n, b = op.n, op.n.bit_length()
        t = -pow(13, -1, n) % n
        u = field(8, (0, 0), n)[0] if j == 8 else t
        a = op.split(u)
        log = b.bit_length()-1
        lengths = (isqrt(log), log, isqrt(isqrt(b)))
        for k in lengths:
            for _ in range(k):
                a = op.step(a, a, op.split(2))
            u = D(u, 1 << k, n)
            assert op.normalize(a) == u
            print("接续", b, j, r, op.d, op.w, k, u % 10**8, *op.report(), flush=True)


def mixed():
    for u, v, r in ((8, 8, 1), (276, 290, 4), (286, 324, 5), (324, 343, 5)):
        op = Dual(u, r, v)
        h, n = op.h, op.n
        t = -pow(13, -1, n) % n
        a, two, three = map(op.split, (t, 2, 3))
        seed = a[:]
        b = op.step(a, a, two)
        for digit in bin((h**3+h) >> u)[3:]:
            if digit == "1":
                a, b = op.step(a, b, seed), op.step(b, b, two)
            else:
                a, b = op.step(a, a, two), op.step(b, a, seed)
        for _ in range(u):
            a = op.step(a, a, two)
        w = op.normalize(a)
        assert D(t, h**3+h, n) == w
        for _ in range(v-1):
            a = op.step(op.step(a, a, three), a, op.zero)
        for _ in range(u-1):
            a = op.step(a, a, two)
        assert op.normalize(a) == D(w, h//6, n) == 1
        print("完整生成与验算", u, v, n.bit_length(), w % 10**10, *op.report(), flush=True)


def legacy():
    from lucas_split_math import legacy as old
    from lucas_split_twist import dense
    old()
    dense()


if __name__ == "__main__":
    {"edge": edge, "growth": growth, "mixed": mixed, "legacy": legacy}[argv[1]]()
