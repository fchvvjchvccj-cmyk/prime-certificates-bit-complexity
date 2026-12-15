"""有分段带的实际双栈。各段只接收上次留下的 X、B 与一元长度。"""
from math import isqrt
from sys import argv
from lucas_blend_stack import bits, Stop
from lucas_span_narrow import Narrow, Readout
from lucas_span_pipe import Pipe, data, dickson


class Chain(Narrow):
    def __init__(self, packed):
        super().__init__(4, packed, 4)
        self.cols = 40
        self.top = [0]*self.cols

    def sweep(self, *args, **kw):
        if self.phase == "入口":
            return Pipe.sweep(self, *args, **kw)
        slots = {"长度": (0, 1, 4), "奇部": range(10), "二部": range(4),
                 "起点": (0, 1), "交付": (0, 1)}[self.phase]
        self.target = tuple(u*4+i for u in slots for i in range(4))
        if self.active != self.target:
            Pipe.sweep(self, lambda *_: None)
            self.active = self.target
            self.top = [v if i in self.active else 0 for i, v in enumerate(self.top)]
        Pipe.sweep(self, *args, **kw)

    def prepare(self, tape):
        # 读 1 到 0 的一元长度。恰好 j 个 1 时，指数在第二列首行。
        self.phase = "长度"
        waiting = True

        def length(row, first):
            nonlocal waiting
            v = [0]*4
            if waiting:
                c = self.get(tape)
                if c is None or (first and not c):
                    self.fail("长度")
                if not c:
                    waiting = False
                    v[0] = 1
            self.store(row, 4, v)
        self.sweep(length)
        if waiting and self.get(tape) != 0:
            self.fail("长度")

        def edge(row, first):
            if first and waiting:
                row[17] = 1
        self.sweep(edge)
        self.store(self.top, 4, [0]*4)
        more = True
        seen = False
        self.put(self.a, 0)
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
            if not seen and rem[0]:
                self.put(self.a, 0)
                seen = True
            if seen:
                self.put(self.a, rem[0])
            self.put(self.a, 1)

    def segment(self, tape):
        self.prepare(tape)
        self.phase = "奇部"
        self.line((2, [], 2), (3, [], 0), (4, [(1, 0)], 0), (5, [(1, 1)], 0))
        a, b = 2, 6
        while self.take(self.a):
            bit = self.take(self.a)
            p = a+2*bit
            q = b+2*(1-bit)
            self.batch(*[(b+i, a+i, p, 0, -2 if i == 2*bit else 0) for i in range(4)])
            self.line((q, [(1, q), (-1, 0)], 0), (q+1, [(1, q+1), (2*bit-1, 1)], 0))
            a, b = b, a
        self.line((0, [(1, a)], 0), (1, [(1, a+1)], 0))
        self.phase = "二部"
        a, b = 0, 2
        # 收窄时需要刷新高位预读，第一次乘法前显式付费。
        self.sweep(lambda *_: None)
        while self.take(self.a):
            self.batch((b, a, a, 0, -2), (b+1, a+1, a, 0, 0))
            a, b = b, a
        if a != 0:
            self.line((0, [(1, a)], 0), (1, [(1, a+1)], 0))
        self.phase = "交付"
        self.sweep(lambda *_: None)

    def execute(self, digits, tape):
        try:
            flag = self.mount_span(digits)
            self.phase = "起点"
            self.line((0, [], -1))
            self.const_div(0, 13, 19 if flag == 10 else 11)
            self.line((1, [(-1, 0)], -52))
            while True:
                tag = self.get(tape)
                if tag == 0:
                    self.finish(True)
                if tag is None:
                    self.fail("缺结束位")
                self.segment(tape)
        except Stop as e:
            assert self.halt == 1
            return e.args[0]


class Inspector(Chain):
    # 整模读数与时间戳不参与机器决策。
    value = Readout.value

    def __init__(self, n, lengths):
        super().__init__(True)
        self.n, self.lengths, self.index = n, iter(lengths), 1
        self.x = -pow(13, -1, n) % n
        self.times = []

    def segment(self, tape):
        t = self.report()[-1]
        super().segment(tape)
        d = next(self.lengths)
        self.times.append((d, self.report()[-1]-t))
        self.index *= 6**d
        x = dickson(self.x, self.index, self.n)
        y = (26*dickson(self.x, self.index+1, self.n)+x) % self.n
        assert (self.value(0), self.value(1)) == (x, y)


def test():
    for j in (2, 4, 5, 8, 11, 16, 32, 68):
        n = data(j)[0]
        g = n.bit_length().bit_length()-1
        lengths = [max(1, min(j, i)) for i in (isqrt(g), g, isqrt(n.bit_length()), j)]
        tape = [c for i in lengths for c in [1]*(i+1)+[0]]+[0]
        a = Inspector(n, lengths)
        assert a.execute(bits(n), iter(tape)) and len(a.times) == len(lengths)
        if j <= 11:
            b = Chain(False)
            assert b.execute(bits(n), iter(tape)) and a.report() == b.report()
        print(j, *a.report(), a.times, flush=True)
    for line in ([1, 0], [1, 1], [1]*10+[0], [1, 1, 0]):
        assert not Chain(False).execute(bits(data(8)[0]), iter(line))


if __name__ == "__main__" and argv[1:] == ["chain"]:
    test()
