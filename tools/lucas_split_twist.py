"""六进制循环移位。块内只对辅助模数和负向四次式折回，块末统一解码。"""
from math import gcd
from random import Random
from sys import argv

from lucas_ray_math import dickson as D


def fold(raw, p):
    ans = raw[:p]
    for k in range(p, 2*p-1):
        if k < 3*p//2:
            ans[k-p] += raw[k]
            ans[k-p//2] -= raw[k]
        else:
            ans[k-p] += 2*raw[k]
            ans[k-3*p//2] -= raw[k]
    return ans


class Cyclic:
    def __init__(self, j, r, height):
        self.j, self.r, self.p = j, r, 4*r
        self.h = h = 6**j
        self.n = h**4+h*h-1
        self.s = 1
        while 6**self.s <= 2*height or gcd(self.s, r) != 1:
            self.s += 1
        self.m = 6**self.s-1
        self.scale = 6**(3*self.s)
        assert self.scale > self.p*self.m**2
        self.w = [6**((i*j+r-1)//r) for i in range(2*self.p+1)]
        self.b = [self.w[i+1]//self.w[i] for i in range(self.p)]
        a = pow(r, -1, self.s)
        self.shift = [((-(i*j) % r)*a) % self.s for i in range(self.p)]
        for i in range(self.p):
            for k in range(self.p):
                b = self.shift[i]+self.shift[k]-self.shift[(i+k) % self.p]
                assert 6**(b % self.s) == self.w[i]*self.w[k]//self.w[i+k]

    def turn(self, x, i):
        # 六进制高部接到最低位。m 对应全 5 字，取零代表。
        u, v = divmod(x % self.m, 6**(self.s-i))
        return u+v*6**i

    def encode(self, v):
        return [self.turn(x, i) for x, i in zip(v, self.shift)]

    def decode(self, v):
        return [(self.turn(x, -i % self.s)+self.m//2) % self.m-self.m//2
                for x, i in zip(v, self.shift)]

    def mul(self, a, b, sub=0):
        def pack(x):
            t = 0
            for d in reversed(x):
                t = t*self.scale+d
            return t

        u = pack(a)
        t = u*(u if a is b else pack(b))
        raw = []
        for _ in range(2*self.p-1):
            t, d = divmod(t, self.scale)
            raw.append(d)
        assert t == 0
        raw[0] -= sub
        return [d % self.m for d in fold(raw, self.p)]

    def carry(self, v, limit):
        for t in range(1, limit+1):
            q, a = [], []
            for x, b in zip(v, self.b):
                c, u = divmod(x, b)
                q.append(c)
                a.append(u)
            c = [q[-1]]+q[:-1]
            c[self.p//2] -= q[-1]
            v = [d+e for d, e in zip(a, c)]
            if max(map(abs, c)) <= 4:
                return v, t
        raise AssertionError("进位未收缩")

    def value(self, v):
        return sum(x*w for x, w in zip(v, self.w)) % self.n


def twist():
    rng = Random(4212)
    for r in (1, 2, 5, 6, 11, 23, 30, 64, 253):
        j = 14*r+r//3
        p = 4*r
        u = 2*6**((j+r-1)//r)
        op = Cyclic(j, r, 16*p*u*u)
        for _ in range(8):
            a, b = ([rng.randrange(-d, 2*d) for d in op.b] for _ in range(2))
            for x, y in ((a, b), (a, a)):
                v = op.decode(op.mul(op.encode(x), op.encode(y), 2))
                assert op.value(v) == (op.value(x)*op.value(y)-2) % op.n
                w, steps = op.carry(v, 4)
                assert op.value(w) == op.value(v)
        print("整数整列", j, r, op.s, op.n.bit_length(), (op.scale**p).bit_length(), steps, flush=True)


def dense():
    rng = Random(42)
    for j, r in ((8, 1), (37, 3), (133, 11), (279, 23)):
        p = 4*r
        u = 2*6**((j+r-1)//r)
        base = Cyclic(j, r, 16*p*u*u)
        a = [rng.randrange(b) for b in base.b]
        if j == 8:
            from lucas_span_check import field
            t = field(j, (0, 0), base.n)[0]
            for i in range(p):
                t, a[i] = divmod(t, base.b[i])
            assert t == 0
        x = base.value(a)
        wrong = base.encode(a)
        for _ in range(2):
            wrong = base.mul(wrong, wrong, 2)
        assert base.value(base.decode(wrong)) != D(x, 4, base.n)
        for length in range(1, 6):
            m = 2**length
            op = Cyclic(j, r, (16*p*u)**m)
            t = op.encode(a)
            for _ in range(length):
                t = op.mul(t, t, 2)
            v = op.decode(t)
            a, steps = op.carry(v, 12*m)
            x = D(x, m, op.n)
            assert op.value(v) == op.value(a) == x
            print("块接续", j, r, length, op.s, steps, x % 10**8, flush=True)


if __name__ == "__main__":
    {"twist": twist, "dense": dense}[argv[1]]()
