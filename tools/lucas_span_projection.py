"""旧样例从 4 冷启动。列运算按整趟压缩，Montgomery 内循环逐乘数位检查。"""
from math import prod
from sys import argv
from lucas_ray_math import dickson


def examples():
    m = prod([41, 43, 47, 53, 59, 61, 67, 71])
    return [6*241*5**410-1, 6*145*m*5**410-1]


class Ledger:
    # 一条有头标志的 24 位记录，含多项式层、商余、游标、两个积和外验槽。
    def __init__(self, n, word=None, serial=False, inner=True):
        self.n = n
        self.b = n.bit_length()
        self.l = self.b+2
        self.w = 24
        self.s = 4*(self.w*self.l+1)
        self.cycles = 0
        self.log = {}
        self.word = word
        self.serial = serial
        self.inner = inner
        self.ticks = 3*self.w*self.l+3+self.b+1
        assert n > 4 and n % 2 == 1
        self.mul = 0
        if word is not None:
            self.sweep()
            self.ticks += self.b+1
            assert 0 <= word < n
        self.mark("冷读")
        # 预置 1，随后轮转指数标记。再两次倍增给 2 和 4 的表示。
        self.sweep()
        x = 1
        for i in range(self.l+2):
            x = 2*x % n
            self.sweep(2)
            if i+1 == self.l:
                self.one = x
            elif i+1 == self.l+1:
                self.two = x
        self.four = x
        self.inv = pow(1 << self.l, -1, n)
        self.mark("建表示")

    def sweep(self, count=1):
        self.cycles += count
        self.ticks += self.s*count

    def mark(self, tag):
        self.log[tag] = self.ticks

    def product(self, q, x, y=None):
        if y is not None and self.serial:
            return self.product(q, x)[0], self.product(q, y)[0]
        n = self.n
        l = self.l
        assert 0 <= q < n and 0 <= x < n and (y is None or 0 <= y < n)
        # 清零和装入乘数最低位，扫 l 趟，末尾一次试减。
        self.sweep(l+2)
        self.mul += 1
        want = (q*x*self.inv % n, q*(y or 0)*self.inv % n)
        if self.inner:
            # 两个通道的加法互不进位。分隔宽度取足，各自的奇数先加 n。
            shift = l+2
            packed = x+((y or 0) << shift)
            mask = (1 << shift)-1
            z = 0
            e = q
            for _ in range(l):
                if e & 1:
                    z += packed
                e >>= 1
                if z & 1:
                    z += n
                if (z >> shift) & 1:
                    z += n << shift
                z >>= 1
            a, b = z & mask, z >> shift
            assert a < 2*n and b < 2*n
            assert (a-n if a >= n else a, b-n if b >= n else b) == want
        return want

    def ladder(self, x, k):
        n = self.n
        a, b = self.two, x
        self.sweep()
        for bit in bin(k)[2:] if k else ():
            u, v = self.product(b if bit == "1" else a, a, b)
            c, d = (x, self.two) if bit == "1" else (self.two, x)
            a, b = (u+n-c) % n, (v+n-d) % n
            # 一趟加模数减固定项，一趟试减，一趟移指数标。
            self.sweep(3)
        return a, b

    def ordinary(self, x):
        n = self.n
        self.sweep()
        for _ in range(self.b):
            for triple in (True, True, False, False):
                t = self.product(x, x)[0]
                if triple:
                    # 3 倍的表示由 2 倍与 1 倍相加并约化，在首次前统一收费。
                    x = self.product(x, (t-3*self.one) % n)[0]
                else:
                    x = (t-self.two) % n
                self.sweep(2)
            self.sweep()
        self.sweep(2)
        return x

    def choose(self):
        n, b = self.n, self.b
        a = e = n+1
        m = 1
        self.sweep()
        if b <= 1000:
            k = next(i for i in range(1, 11) if i**3 >= b)
            for _ in range(k):
                self.sweep()
                e, t = divmod(e, 5)
                m *= 5
                assert t == 0
        else:
            # 有限样例程序限制 b 不超过 1024。试除、替换及选入后的另一次短除收费。
            assert b <= 1024
            hits = 0
            for i in range(2, b+1):
                first = True
                while True:
                    self.sweep(2)
                    q, t = divmod(a, i)
                    if t:
                        break
                    a = q
                    if first and i*i > b:
                        self.sweep()
                        e, u = divmod(e, i)
                        assert not u
                        hits += 1
                        m *= i
                        if hits == 8:
                            break
                    first = False
                if hits == 8:
                    break
        assert m*e == n+1 and m > 1
        self.mark("选阶及除法")
        return e, m

    def jump(self, x, m):
        assert self.ladder(x, m) == (self.two, x)
        self.sweep()
        self.mark("相邻返回")
        r = 1
        self.sweep()
        for _ in range(self.b):
            y = 4*r % m
            r = (8*y+y) % m
            # 五次倍增、一次相加各含一次试减，另移一次标志。
            self.sweep(13)
        self.mark("约指数")
        return self.ladder(x, r)[0]

    def finish(self, x):
        self.mark("至终点")
        t = self.product(1, x)[0]
        self.sweep()
        if self.word is None:
            self.ticks += self.b
        else:
            assert t == self.word
        self.ticks += 1
        self.mark("首停")
        return t

    def run(self, mode):
        x = self.four
        if mode.startswith("投影"):
            e, m = self.choose()
            x = self.ladder(x, e)[0]
            self.mark("长投影")
        else:
            m = self.n+1
            self.sweep()
        if mode.endswith("直走"):
            x = self.ordinary(x)
        else:
            x = self.jump(x, m)
        return self.finish(x)


def run(n, inner):
    print("位长", n.bit_length(), flush=True)
    for mode in ("原始直走", "原始返回", "投影直走", "投影返回"):
        g = Ledger(n, inner=inner)
        z = g.run(mode)
        # 以下是测试参照。验证程序从头计算，与这些参照不共享结果。
        e, m = Ledger(n, inner=False).choose() if mode.startswith("投影") else (1, n+1)
        x = dickson(4, e, n)
        assert z == dickson(x, 36**g.b, n) == dickson(4, e*36**g.b, n)
        assert dickson(x, m, n) == 2 and dickson(x, m+1, n) == x
        assert dickson(4, (n+1)//5, n) != 2
        v = Ledger(n, z, inner=False)
        assert v.run(mode) == z
        print(mode, "批、趟、单趟", g.mul, g.cycles, g.s, "冷生成、冷验、计独立自验及外验",
              g.ticks, v.ticks, g.ticks+2*v.ticks, g.log, flush=True)
        if mode == "投影返回":
            w = Ledger(n, serial=True, inner=False)
            assert w.run(mode) == z
            print("拆通道", w.log, "m,e,r 位长", m.bit_length(), e.bit_length(),
                  pow(36, g.b, m).bit_length(), flush=True)


if __name__ == "__main__":
    run(examples()[int(argv[1])], len(argv) == 2)
