"""原族冷启动。指数放在栈底，最后一组乘加同步减固定迹。"""
from sys import argv
from lucas_blend_stack import Stop, bits
from lucas_span_pipe import Pipe, Fuel, data, field, dickson
from lucas_span_stack import rot
from lucas_span_narrow import Narrow, Readout, StopAt, run


class Weave(Narrow):
    mix = None

    def constants(self):
        # c*n-1 的四列低端偏移。相邻列的除法余数相消。
        rem = self.c
        self.init = []
        for v in (0, self.c, 0, -self.c-1):
            rem = (self.h13*rem+v) % 13
            self.init.append(v-rem)
        self.init.reverse()
        assert rem == 0

    def digit(self):
        z = [v % 6 for v in self.tmp]
        self.tmp = [(v-13*y)//6 for v, y in zip(self.tmp, z)]
        return z

    def sweep(self, forward, reverse=None, end=None, drain=False):
        if self.phase == "入口":
            return Pipe.sweep(self, forward, reverse, end, drain)
        slots = {"编码": (4,), "起点": range(4), "投影": range(4),
                 "倍增": (0, 2), "保存": (0, 2, 5), "字段": (4, 5),
                 "终检三": (0, 2, 3, 5) if self.gen else (2, 3, 5),
                 "终检二": (0, 2, 5) if self.gen else (2, 5),
                 "输出": (4, 5)}[self.phase]
        self.target = tuple(4*u+i for u in slots for i in range(4))
        if self.active != self.target:
            assert self.mix is None
            Pipe.sweep(self, lambda *_: None)
            self.active = self.target
            self.top = [v if i in self.active else 0 for i, v in enumerate(self.top)]
        if self.mix is None or not self.enabled:
            return Pipe.sweep(self, forward, reverse, end, drain)
        # 游标已吞至末行或只吞剩余短组时，下一趟便是当前批的最后一趟。
        marker = last = False
        if self.final:
            self.start_sub()

        def scan(row, first):
            forward(row, first)
            if self.final:
                self.subtract(row)

        def back(row, first):
            nonlocal marker, last
            reverse(row, first)
            last = bool(row[-2])
            marker |= last
        Pipe.sweep(self, scan, back, end, drain)
        self.used = self.final
        self.final = last or not marker

    def start_sub(self):
        self.tmp = self.init[:]
        self.borrow = [0]*4

    def subtract(self, row):
        for i, v in enumerate(self.digit()):
            pos = 4*self.mix+i
            self.borrow[i], row[pos] = divmod(row[pos]-v+self.borrow[i], 6)

    def queue(self, dst, c):
        if dst == self.mix:
            assert self.used
            c = [u+v for u, v in zip(c, rot(self.borrow))]
        super().queue(dst, c)

    def encode(self):
        # 首行的 H 和 H³ 对应两处 1。不断右移，先压低位，最高位最先弹出。
        self.h13 = 1

        def init(row, first):
            self.h13 = 6*self.h13 % 13
            self.store(row, 4, [0, int(first), 0, int(first)])
        self.sweep(init)
        self.constants()
        self.put(self.a, 0)
        more = True
        odd = False
        while more:
            more = False
            rem = []

            def start(row, first):
                if first:
                    rem.extend([v % 2 for v in row[17:20]]+[0])

            def half(row, first):
                nonlocal more
                for i in range(4):
                    row[16+i], rem[i] = divmod(6*rem[i]+row[16+i], 2)
                    more |= bool(row[16+i])
            self.sweep(start, half)
            odd |= bool(rem[0])
            if odd:
                self.put(self.a, rem[0])
                self.put(self.a, 1)

    def project(self):
        self.phase = "编码"
        self.encode()
        self.phase = "起点"
        self.tmp = self.init[:]

        def initial(row, first):
            self.store(row, 0, self.digit())
        self.sweep(initial)
        if self.take(self.a) != 1 or self.take(self.a) != 1:
            self.fail("指数")
        self.batch((1, 0, 0, 0, -2))
        self.phase = "投影"
        a, b, x, y = 0, 1, 2, 3
        while self.take(self.a):
            bit = self.take(self.a)
            c = b if bit else a
            sq, self.mix = (y, x) if bit else (x, y)
            self.final = self.used = False
            self.batch((sq, c, c, 0, -2), (self.mix, a if bit else b, c, 0, 0))
            if not self.enabled:
                self.start_sub()
                self.sweep(lambda row, _: self.subtract(row))
                self.store(self.top, self.mix, [u+v for u, v in zip(
                    self.vec(self.top, self.mix), self.borrow)])
                self.fold([self.mix])
            self.mix = None
            a, b, x, y = x, y, a, b
        self.phase = "倍增"
        for _ in self.indices():
            self.batch((x, a, a, 0, -2))
            a, x = x, a
        return a

    def finish_field(self):
        # 自验时保存槽 5，独验则覆盖它。先做完三部再收窄做二部。
        a, x = 5, 2
        self.phase = "终检三"
        for _ in self.indices(1):
            self.batch((3, a, a, 0, 0))
            self.batch((x, 3, a, -3, 0))
            a, x = x, (0 if self.gen and a == 5 else a)
        self.phase = "终检二"
        for _ in self.indices(1):
            self.batch((x, a, a, 0, -2))
            a, x = x, a
        return a

    def execute(self, digits, proof=None):
        self.gen = proof is None
        try:
            self.c = 11 if self.mount_span(digits) == 10 else 6
            if self.gen:
                u = self.project()
                self.phase = "保存"
                self.line((5, [(1, u)], 0))
                self.canonical(5)
            else:
                self.phase = "字段"
                self.field_io(5, iter(proof))
            u = self.finish_field()
            self.canonical(u)
            ok = not any(self.vec(self.top, u))

            def check(row, first):
                nonlocal ok
                ok &= self.vec(row, u) == [int(first), 0, 0, 0]
            self.sweep(check)
            if not ok:
                self.fail("末值")
            if self.gen:
                self.phase = "输出"
                self.field_io(5)
            self.finish(True)
        except Stop as e:
            assert self.halt == 1 and (not self.out or e.args[0])
            if not self.packed:
                assert self.push-self.pop == len(self.a)+len(self.b)
            return e.args[0]


class Audit(Weave):
    # 只读观察器。阶段内的最后一条栈指令之后才结算。
    value = Readout.value

    def __init__(self, n):
        super().__init__(4, True, 4)
        self.n, self.samples, self.stages = n, 0, {}
        self.seed = -pow(13, -1, n) % n if n % 13 else 0

    def batch(self, *jobs):
        assert self.mix is None or self.enabled or self.phase == "投影"
        out = [(d, (self.value(l)+a)*self.value(r)+v-
                (self.seed if d == self.mix and self.enabled else 0)) for d, l, r, a, v in jobs]
        super().batch(*jobs)
        for d, m in out:
            assert self.value(d) == m % self.n, (self.phase, self.batches, d)
        self.samples += len(jobs)

    def project(self):
        u = super().project()
        assert self.value(u) == self.expected
        return u

    def sweep(self, *a, **kw):
        self.stages.setdefault(self.phase, self.report()[-1])
        super().sweep(*a, **kw)


class Meter(Weave, StopAt):
    pass


def formula(j, n, gen, ok):
    # 独立计数，不读被测机的状态、扫描次数或日志。
    b = n.bit_length()
    width = [6, 15, 27, 39, 51]

    def turn(a, c):
        return 4+j*(width[a]+3*width[c])

    def scan(d):
        return turn(d, d)

    def cold(a, c):
        return 4+6*a+18*c

    total, size, k = 5*b+4, 0, 1
    for i in reversed(range(b)):
        new = size
        while (n >> i) >= k:
            k *= 6
            new += 1
        total += cold(size, new)
        size = new
    assert size == 4*j+1
    total += (2*j+2)*cold(size, size)+cold(size, 2*j)+cold(2*j, j)+2*scan(0)
    q = (j+3)//4
    if gen:
        m = (6**(3*j)+6**j).bit_length()
        h = m-j
        total += turn(0, 1)+(m+1)*scan(1)+4*h+2
        total += turn(1, 4)+(1+h*q)*scan(4)
        total += turn(4, 2)+(j+2+j*q)*scan(2)
        total += turn(2, 3)+10*scan(3)
    else:
        total += turn(0, 2)+(2*b+11)*scan(2)+5*b+3
    d = 4 if gen else 3
    total += turn(d-1, d)+(j+1+2*(j-1)*q)*scan(d)
    total += turn(d, d-1)+(j+10+(j-1)*q)*scan(d-1)
    if gen and ok:
        total += turn(3, 2)+(1+b)*scan(2)+b
    return total+1


def audit(j, physical=True):
    n, _, good, _ = data(j)
    w, r, ok = field(j, (0, 0), n)
    assert ok == good
    cert = bits(w, n.bit_length())
    for word in (None, cert):
        v = Audit(n)
        v.expected = w
        assert v.execute(bits(n), word) == ok
        assert v.out == (cert if word is None and ok else [])
        if j >= 8:
            assert v.report()[-1] == formula(j, n, word is None, ok), (
                v.report()[-1], formula(j, n, word is None, ok))
        if physical:
            z = Weave(4, False, 4)
            assert z.execute(bits(n), word) == ok and z.out == v.out
            assert z.report() == v.report()
        print(j, "G" if word is None else "V", ok, *v.report(), v.samples,
              v.stages, dict(v.cost), flush=True)


def fuel(x, w, expected):
    op = Weave(4, False, 4)
    assert op.execute(x, w) == expected
    t = op.report()[-1]
    try:
        Meter(t-1).execute(x, w)
    except Fuel:
        pass
    else:
        raise AssertionError("提前停机")
    m = Meter(t)
    assert m.execute(x, w) == expected and m.fuel == 0 and m.out == op.out
    print("首停", len(x), None if w is None else len(w), expected, op.reason, t, flush=True)


def bad():
    n = data(8)[0]
    z, r, _ = field(8, (0, 0), n)
    x, w = bits(n), bits(z, n.bit_length())
    for y in (None, w, [], w[:-1], w+[0], w+[1]*10000, bits(n), [1]*len(w),
              bits(0, len(w)), bits(z+1, len(w)), bits(z ^ 1, len(w))):
        fuel(x, y, y is None or y == w)
    for a in (0, 1, 13, 6**8+6**3-1, 6**12+6**6-1, n+2, data(4)[0]):
        fuel(bits(a), None, False)
    count = 0
    for j in (2, 4, 5, 8, 10, 11, 14, 20, 32):
        n = data(j)[0]
        z, r, _ = field(j, (0, 0), n)
        for u in (0, 1, 2, 3, n-1, n-2, n//2, z, (z+1) % n):
            assert Weave(4, True, 4).execute(bits(n), bits(u, n.bit_length())) == (
                dickson(u, r, n) == 1)
            count += 1
    print("独验", count)


def bit():
    assert run(8, physical=True) == (678603, 306806, 985409)
    for j in (2, 4, 5, 8, 10, 11, 14):
        audit(j)


def long():
    for j in (16, 17, 20, 22, 23, 32, 50, 68):
        audit(j, False)


if __name__ == "__main__":
    {"bit": bit, "bad": bad, "long": long}[argv[1]]()
