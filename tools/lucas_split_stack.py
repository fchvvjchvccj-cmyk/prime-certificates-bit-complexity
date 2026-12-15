"""四列逐位双栈。每批最后一次去程删除失活的载荷，计数嵌在首次正扫。"""
from sys import argv

from lucas_weave_stack import (Weave, Audit, StopAt, bits, data, field, Fuel, dickson,
                               formula as old_formula)
from lucas_span_stack import rot


def width(d):
    return (6**d-1).bit_length()+3


class Split(Weave):
    slim = None
    jobs = ()
    tick = None

    def pack(self, dst, row):
        active = self.slim if self.slim and dst is self.a else self.target
        data = [row[i] for i in active]+row[-2:]
        w = width(len(active))
        if self.packed:
            dst.append(tuple(data))
            self.push += w-1
        else:
            for f in row[-2:]:
                self.put(dst, f)
            t = 0
            for d in reversed(data[:-2]):
                assert 0 <= d < 6
                t = 6*t+d
            for i in reversed(range(w-3)):
                self.put(dst, (t >> i) & 1)
        self.put(dst, 1)

    def unpack(self, src):
        active = self.active if src is self.b else self.slim or self.target
        w = width(len(active))
        if self.packed:
            self.pop += w-1
            data = src.pop()
        else:
            t = sum(self.take(src) << i for i in range(w-3))
            data = []
            for _ in active:
                t, d = divmod(t, 6)
                data.append(d)
            assert not t
            v = self.take(src)
            data.extend((self.take(src), v))
        row = [0]*self.cols+list(data[-2:])
        for i, x in zip(active, data):
            row[i] = x
        return row

    def mount(self, tape):
        self.put(self.a, 0)
        while (d := self.get(tape)) is not None:
            self.put(self.a, d)
            self.put(self.a, 1)
        self.put(self.b, 0)
        more = True
        while more:
            c, base = 0, 1
            for _ in range(4):
                if not self.take(self.a):
                    more = False
                    break
                c = 2*c+self.take(self.a)
                base *= 2
            if base == 1:
                break

            def update(row, first):
                nonlocal c
                c, row[0] = divmod(base*row[0]+c, 6)

            def extend():
                nonlocal c
                while c:
                    c, v = divmod(c, 6)
                    self.pack(self.a, [v]+[0]*(self.cols+1))
            self.sweep(update, end=extend)

        # 数位模式 5^m 0^m 1，模十二计 m，另用消标法验两段等长。
        state = size = 0

        def shape(row, first):
            nonlocal state, size
            if state == 0 and row[0] == 5:
                size = (size+1) % 12
            elif state <= 1 and row[0] == 0:
                state = 1
            elif state == 1 and row[0] == 1:
                state = 2
            else:
                self.finish(False)
        self.sweep(shape)
        if state != 2 or size not in (4, 8, 10):
            self.finish(False)
        while True:
            seen = [False, False]

            def match(row, first):
                t = int(row[0] == 0)
                if row[0] != 1 and not row[-1] and not seen[t]:
                    seen[t] = True
                    row[-1] = 1
            self.sweep(match)
            if seen[0] != seen[1]:
                self.finish(False)
            if not seen[0]:
                break

        def shrink(row, first):
            if row[0] != 5:
                return False
            row[0] = row[-1] = 0
        self.sweep(shrink)
        return size

    def mount_span(self, digits):
        flag = super().mount_span(digits)
        size = 0

        def count(row, first):
            nonlocal size
            size = min(16, size+1)
        self.sweep(count)
        self.io = min(4, size)
        if size == 16:
            self.group = 8
            self.cap = 170*6**8
        return flag

    def queue(self, dst, c):
        if dst == self.mix:
            assert self.used
            c = [u+v for u, v in zip(c, rot(self.borrow))]
        self.pending[dst] = c
        for i, d in enumerate(c):
            assert abs(d) < self.cap
            p = 4*dst+i
            if self.rest < self.cap:
                t = (self.low[p]+d)//self.rest
            else:
                t = int(d > self.high[p])-int(-d > self.low[p])
            self.top[p], self.head[p] = divmod(self.head[p]+t, 6**self.group)

    def block_div(self, regs):
        # 除数整除每列基数。汇集相邻列的低部，回程并行右移。
        base = 1 << self.io
        rem = {u: [0, 0, 0, self.top[4*u+3] % base] for u in regs}
        for u in regs:
            self.top[4*u+3] //= base
        more = bool(self.top[4*regs[0]+3])
        place = 1

        def gather(row, first):
            nonlocal place
            for u in regs:
                for i in range(3):
                    rem[u][i] = (rem[u][i]+place*row[4*u+i+1]) % base
            place = 6*place % base

        def shift(row, first):
            nonlocal more
            for u in regs:
                for i in range(4):
                    d = 4*u+i
                    row[d], rem[u][i] = divmod(6*rem[u][i]+row[d], base)
                    if u == regs[0]:
                        more |= bool(row[d])
        self.sweep(gather, shift)
        return more, [rem[u][0] for u in regs]

    def encode(self):
        self.h13 = 1

        def start(row, first):
            self.h13 = 6*self.h13 % 13
            self.store(row, 4, [0, int(first), 0, int(first)])
        self.sweep(start)
        self.constants()
        self.put(self.a, 0)
        more, seen = True, False
        while more:
            more, (v,) = self.block_div((4,))
            for i in range(self.io if more else v.bit_length()):
                d = (v >> i) & 1
                seen |= bool(d)
                if seen:
                    self.put(self.a, d)
                    self.put(self.a, 1)

    def field_io(self, u, tape=None):
        self.modulus(4)
        if tape is not None:
            self.put(self.a, 0)
        more = True
        while more:
            more, rem = self.block_div((4,) if tape is not None else (4, u))
            count = self.io if more else rem[0].bit_length()
            for i in range(count):
                if tape is None:
                    self.out.append((rem[1] >> i) & 1)
                    self.write += 1
                else:
                    bit = self.get(tape)
                    if bit is None:
                        self.fail("短字段")
                    self.put(self.a, bit)
                    self.put(self.a, 1)
        if tape is None:
            return
        if self.get(tape) is not None:
            self.fail("尾长")
        self.line((u, [], 0))
        # 头组宽度在第一次退栈前已经由模数决定。每组都保留跨列顶字。
        more = True
        while more:
            value = 0
            for _ in range(count):
                flag = self.take(self.a)
                assert flag == 1
                value = 2*value+self.take(self.a)
            base = 1 << count
            t = self.vec(self.top, u)
            c = [value]+[base*z for z in t[:-1]]

            def add(row, first):
                for i in range(4):
                    c[i], row[u*4+i] = divmod(base*row[u*4+i]+c[i], 6)
            self.sweep(add)
            c[-1] += base*t[-1]
            self.store(self.top, u, c)
            count = self.io
            more = bool(self.take(self.a))
            if more:
                self.put(self.a, 1)
        self.shift_n(u, [0], True)
        if self.shift_n(u, [-1])[-1] >= 0:
            self.fail("非规范")

    def indices(self, skip=0, first_part=False):
        assert not first_part and skip in (0, 1)
        reset = True
        while True:
            self.tick = (reset, skip)
            self.more = False
            yield None
            assert self.tick is None
            if not self.more:
                return
            reset = False

    def batch(self, *jobs):
        self.jobs = jobs
        self.last = False
        super().batch(*jobs)
        self.jobs = ()

    def sweep(self, forward, reverse=None, end=None, drain=False):
        mark = self.tick
        self.tick = None
        done = False
        skip = mark[1] if mark and mark[0] else 0

        def scan(row, first):
            nonlocal done, skip
            if mark:
                if mark[0]:
                    row[-1] = int(not skip)
                    skip = 0
                if row[-1]:
                    if done:
                        self.more = True
                    else:
                        row[-1] = 0
                        done = True
            return forward(row, first)

        if not (self.jobs and self.enabled):
            return super().sweep(scan, reverse, end, drain)
        assert reverse and not drain
        # 首批的目标帧若有变化，父类先做换帧。首批至少两组，故那时没有裁剪。
        if self.last and self.phase != "起点":
            keep = {d for d, *_ in self.jobs}
            if self.gen and self.phase.startswith("终检"):
                keep.add(5)
            if self.phase == "终检三" and 3 in keep:
                keep.add(self.jobs[0][1])
            self.slim = tuple(i for i in self.active if i//4 in keep)
            assert self.slim
        marker = last = False

        def back(row, first):
            nonlocal marker, last
            reverse(row, first)
            last = bool(row[-2])
            marker |= last
        super().sweep(scan, back, end, drain)
        self.slim = None
        self.last = last or not marker


class Observe(Split):
    value = Audit.value

    def __init__(self, n):
        super().__init__(4, True, 4)
        self.seed = -pow(13, -1, n) % n
        self.n, self.samples, self.stages = n, 0, {}

    def project(self):
        u = super().project()
        assert self.value(u) == self.expected
        return u

    def batch(self, *jobs):
        out = [(d, (self.value(l)+a)*self.value(r)+v-
                (self.seed if d == self.mix and self.enabled else 0)) for d, l, r, a, v in jobs]
        super().batch(*jobs)
        for d, m in out:
            assert self.value(d) == m % self.n, (self.phase, self.batches, d)
        self.samples += len(jobs)

    def sweep(self, *a, **kw):
        self.stages.setdefault(self.phase, self.report()[-1])
        super().sweep(*a, **kw)


class Meter(Split, StopAt):
    pass


def formula(j, n, gen, ok):
    # 原族 j 至少为八。独立计数组，含每次切换和归一化。
    def turn(a, c):
        return 4+j*(w[a]+3*w[c])

    def scan(d):
        return turn(d, d)

    w = [width(1)]+[width(4*i) for i in range(1, 5)]
    b = n.bit_length()
    total, size, z = 5*b+4, 0, 1
    for i in range(max(0, b-4), -4, -4):
        new = size
        while (n >> max(0, i)) >= z:
            z *= 6
            new += 1
        total += 4+6*size+18*new
        size = new
    assert size == 4*j+1
    total += (2*j+2)*(4+24*size)+4+6*size+36*j+4+12*j+18*j+3*scan(0)
    g = 8 if j >= 16 else 4
    q = (j+g-1)//g
    t = (b+3)//4
    if gen:
        m = (6**(3*j)+6**j).bit_length()
        h = m-j
        total += turn(0, 1)+(1+(m+3)//4)*scan(1)+4*h+2
        total += turn(1, 4)+(1+h*q)*scan(4)-2*j*(h-1)*(w[4]-w[2])
        total += turn(4, 2)+j*q*scan(2)-2*j*j*(w[2]-w[1])
        total += turn(2, 3)+10*scan(3)
    else:
        total += turn(0, 2)+(2*t+11)*scan(2)+5*b+3+2*(t-1)
    d = 4 if gen else 3
    total += turn(d-1, d)+2*(j-1)*q*scan(d)-2*j*(j-1)*(2*w[d]-w[d-1]-w[d-2])
    total += turn(d, d-1)+(9+(j-1)*q)*scan(d-1)-2*j*(j-1)*(w[d-1]-w[d-2])
    if gen:
        # 三部的第一批仍用保存副本，去程只保留两槽。
        total -= 2*j*(w[3]-w[2])
    if gen and ok:
        total += turn(3, 2)+(1+t)*scan(2)+b
    return total+1


def audit(j, physical=True):
    n, _, good, _ = data(j)
    w, r, ok = field(j, (0, 0), n)
    assert ok == good
    cert = bits(w, n.bit_length())
    for word in (None, cert):
        v = Observe(n)
        v.expected = w
        assert v.execute(bits(n), word) == ok
        assert v.out == (cert if word is None and ok else [])
        if j >= 8:
            assert v.report()[-1] == formula(j, n, word is None, ok), (
                v.report()[-1], formula(j, n, word is None, ok))
        if physical:
            z = Split(4, False, 4)
            assert z.execute(bits(n), word) == ok and z.out == v.out
            assert z.report() == v.report()
        print(j, "G" if word is None else "V", ok, *v.report(), v.samples,
              v.stages, dict(v.cost), '旧步数', old_formula(j, n, word is None, ok) if j >= 8 else 0, flush=True)


def fuel(x, w, expected):
    op = Split(4, False, 4)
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
            assert Split(4, True, 4).execute(bits(n), bits(u, n.bit_length())) == (
                dickson(u, r, n) == 1)
            count += 1
    print("独验", count)


def bit():
    assert old_formula(8, data(8)[0], True, True) == 478477
    for j in (8, 2, 4, 5, 10, 11, 14, 16, 20):
        audit(j)


def long():
    for j in (16, 17, 20, 22, 23, 32, 50, 68):
        audit(j, False)


if __name__ == "__main__":
    {"bit": bit, "bad": bad, "long": long}[argv[1]]()
