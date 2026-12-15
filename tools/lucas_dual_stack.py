"""等宽四列双栈。两路读同一输入，末回程分别存半余数，下一正扫完成重构。"""
from sys import argv

from lucas_blend_stack import Machine
from lucas_span_stack import product, rot
from lucas_split_stack import Split, Observe, StopAt, Fuel, bits, field, data, dickson, formula


def combine(a, b, c):
    z = rot([x-y for x, y in zip(a, b)])
    z2 = rot(rot(c))
    return [x+y+d+e-t for x, y, t, d, e in zip(a, b, c, z, z2)]


class Core(Split):
    bus = join_steps = short_peak = 0
    channel = None
    cap_group = 24

    def mount_span(self, digits):
        flag = super().mount_span(digits)
        if self.enabled:
            self.cols += 8
            self.top += [0]*8
            size = 0

            def threshold(row, first):
                nonlocal size
                size = min(self.cap_group+6, size+1)
            self.sweep(threshold)
            if size == self.cap_group+6:
                self.group = self.cap_group
        return flag

    def pack(self, dst, row):
        if self.channel != "存" or dst is self.a:
            return super().pack(dst, row)
        # 最后回程按每个槽独立编码，四列载荷恰为十一位。
        if self.packed:
            dst.append(tuple([row[i] for i in self.target]+row[-2:]))
            self.push += 11*(len(self.target)//4)+2
        else:
            for f in row[-2:]:
                self.put(dst, f)
            for i in reversed(self.target[::4]):
                value = 0
                for d in reversed(row[i:i+4]):
                    assert 0 <= d < 6
                    value = 6*value+d
                for k in reversed(range(11)):
                    self.put(dst, (value >> k) & 1)
        self.put(dst, 1)

    def unpack(self, src):
        if self.channel != "取" or src is self.a:
            return super().unpack(src)
        if self.packed:
            data = src.pop()
            self.pop += 11*(len(self.active)//4)+2
            row = [0]*self.cols+list(data[-2:])
            for i, x in zip(self.active, data):
                row[i] = x
            self.bus += len(self.lanes_used)*11
            return row
        row = [0]*(self.cols+2)
        for i in self.active[::4]:
            value = 0
            for k in range(11):
                value += self.take(src) << k
                if i//4 in self.lanes_used:
                    self.bus += 1
            for k in range(4):
                value, row[i+k] = divmod(value, 6)
            assert not value
        row[-1] = self.take(src)
        row[-2] = self.take(src)
        return row

    def batch(self, *jobs):
        if not self.enabled:
            return super().batch(*jobs)
        self.batches += 1
        mix = self.mix
        self.mix = None
        m = 1 << 18
        # 预取两输入的低十八位，正扫同时消去本次循环的计数标志。
        low, mul = [0]*self.cols, 1

        def gather(row, first):
            nonlocal mul
            for i in self.active:
                low[i] = (low[i]+mul*row[i]) % (2*m)
            mul = 6*mul % (2*m)
        self.sweep(gather)
        low = [(v+mul*t) % m for v, t in zip(low, self.top)]
        base = 6**self.group
        digits, short, lanes = [], [], []
        for h, (dst, l, r, adj, add) in enumerate(jobs):
            digits.append([base*x+y for x, y in zip(self.vec(self.top, r), self.vec(self.head, r))])
            x = self.vec(low, l)
            x[0] = (x[0]+adj) % m
            v = product(x, self.vec(low, r))
            v[0] += add
            short.append([z % m for z in v])
            lanes.append((dst, 6+h))
        self.lanes_used = {v for pair in lanes for v in pair}
        normal = self.active
        self.target = normal+tuple(range(24, 24+4*len(jobs)))
        pending = [[[0]*4, [0]*4] for _ in jobs]
        boot, last = True, False
        while True:
            # h 为上次除 B 的有符号商，按正负两路各自折回底端。
            carry = [[[base*z for z in lane] for lane in pair] for pair in pending]
            residues = [0]*self.cols
            place = 1
            if last and mix is not None:
                self.start_sub()

            def scan(row, first):
                nonlocal place
                t = self.digit() if last and mix is not None else [0]*4
                for h, (dst, l, r, adj, add) in enumerate(jobs):
                    a = self.vec(row, l)
                    if first:
                        a[0] += adj
                    v = product(a, digits[h])
                    if last and first:
                        v[0] += add
                    if last and dst == mix:
                        for i in range(4):
                            v[i] -= t[i]
                            short[h][i] = (short[h][i]-t[i]*place) % m
                    for g, slot in enumerate(lanes[h]):
                        for i in range(4):
                            p = slot*4+i
                            val = v[i]+carry[h][g][i]+(0 if boot else base*row[p])
                            carry[h][g][i], row[p] = divmod(val, 6)
                            if last:
                                residues[p] = (residues[p]+place*row[p]) % (2*m)
                place = place*6 % (2*m)

            prev = more = marker = bottom = False
            todo = 0
            skip = self.group if boot else 0
            scale = 1
            nxt = [[0]*4 for _ in jobs]
            corrections = []
            parity = [0]*self.cols

            def end():
                for h, (_, l, _, _, _) in enumerate(jobs):
                    raw = product(self.vec(self.top, l), digits[h])
                    halves, lows = [], []
                    for g, slot in enumerate(lanes[h]):
                        small, us = [], []
                        sign = 1-2*g
                        for i in range(4):
                            p = slot*4+i
                            q = sign*(carry[h][g][i]+raw[i])
                            assert abs(q) <= 648*6**self.group
                            pending[h][g][i] = q
                            if last:
                                a = residues[p]
                                parity[p] = (a+q) % 2
                                k = (a % 2+q-sign*parity[p])//2
                                small.append(k)
                                us.append((a//2+k+(place//2)*parity[p]) % m)
                        halves.append(small)
                        lows.append(us)
                    if last:
                        b = place % m
                        inv = pow((b*b-1) % m, -1, m)
                        c = [((t-(b+1)*u-(1-b)*w)*inv+m//2) % m-m//2
                             for t, u, w in zip(short[h], *lows)]
                        self.short_peak = max(self.short_peak, *map(abs, c))
                        assert self.short_peak <= 65536
                        corrections.append(combine(*halves, c))

            def back(row, first):
                nonlocal prev, more, marker, bottom, skip, todo, scale
                if last:
                    for slot in self.lanes_used:
                        for p in range(4*slot, 4*slot+4):
                            row[p], parity[p] = divmod(6*parity[p]+row[p], 2)
                    row[-2] = 0
                    return
                if skip:
                    skip -= 1
                    prev = not skip
                    row[-2] = 0
                    return
                if prev:
                    todo = self.group
                prev = bool(row[-2]) and not boot
                bottom = todo == 1
                marker |= bottom
                row[-2] = int(bottom)
                if todo:
                    more = True
                    scale *= 6
                    todo -= 1
                    for h, job in enumerate(jobs):
                        nxt[h] = [6*x+y for x, y in zip(nxt[h], self.vec(row, job[2]))]

            self.channel = "存" if last else None
            Machine.sweep(self, scan, back, end)
            self.active = self.target
            if last:
                break
            assert more
            last = bottom or not marker
            digits, base, boot = nxt, scale, False

        # 两通道半余数从栈上逐槽弹出。补底端修正，末商保留到下一次计算。
        def clean(row, first):
            for h, (dst, extra) in enumerate(lanes):
                v = combine(self.vec(row, dst), self.vec(row, extra), [0]*4)
                for i in range(4):
                    corrections[h][i], row[4*dst+i] = divmod(corrections[h][i]+v[i], 6)
        self.target = normal
        self.channel = "取"
        before = self.pop+self.push
        Machine.sweep(self, clean)
        self.join_steps += self.pop+self.push-before
        self.active = normal
        for (dst, _), v in zip(lanes, corrections):
            assert all(abs(a) <= 8 for a in v)
            self.store(self.top, dst, v)
        self.channel = None
        self.mix = mix


class Check(Observe, Core):
    pass


class Meter(Core, StopAt):
    pass


def predict(j, n, gen, ok):
    # 独立于实跑路径逐段计费。基准冷启动仍由上一轮前缀长度求和。
    def w(d):
        return 6 if not d else (6**(4*d)-1).bit_length()+3

    def scan(d):
        return 4+4*j*w(d)

    old = 8 if j >= 16 else 4
    g = 24 if j >= 30 else old
    q, q0 = (j+g-1)//g, (j+old-1)//old

    def delta(d, h, slim):
        wide = w(d+h)
        sep = 11*(d+h)+3
        now = scan(d)+4+j*(w(d)+3*wide)+(q-1)*scan(d+h)+j*(sep-wide)
        now += 4+j*(sep+3*w(d))
        before = q0*scan(d)-2*j*(w(d)-w(slim))
        return now-before

    total = formula(j, n, gen, ok)+scan(0)
    if gen:
        h = (6**(3*j)+6**j).bit_length()-j
        total += delta(4, 1, 4)+(h-1)*delta(4, 2, 2)+j*delta(2, 1, 1)
    d = 4 if gen else 3
    total += (j-1)*(delta(d, 1, d-1)+delta(d, 1, d-2)+delta(d-1, 1, d-2))
    if gen:
        total += 2*j*(w(3)-w(2))
    return total


def audit(j, physical=True):
    n, _, good, _ = data(j)
    w, r, ok = field(j, (0, 0), n)
    assert ok == good
    cert = bits(w, n.bit_length())
    for word in (None, cert):
        v = Check(n)
        v.expected = w
        assert v.execute(bits(n), word) == ok
        assert v.out == (cert if word is None and ok else [])
        if j >= 8:
            assert v.bus == 22*j*v.samples
            assert v.report()[-1] == predict(j, n, word is None, ok), (
                v.report()[-1], predict(j, n, word is None, ok))
        if physical:
            z = Core(4, False, 4)
            assert z.execute(bits(n), word) == ok and z.out == v.out
            assert z.report() == v.report()
        print(j, "G" if word is None else "V", ok, *v.report(), v.samples, v.bus, v.join_steps, v.short_peak,
              v.stages, '旧步数', formula(j, n, word is None, ok) if j >= 8 else 0, flush=True)


def fuel(x, w, expected):
    op = Core(4, False, 4)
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
            assert Core(4, True, 4).execute(bits(n), bits(u, n.bit_length())) == (
                dickson(u, r, n) == 1)
            count += 1
    print("独验", count)


def bit():
    assert formula(8, data(8)[0], True, True) == 282557
    for j in (8, 2, 4, 5, 10, 11, 14, 16, 20, 32):
        audit(j)


def long():
    for j in (28, 29, 32, 50, 68, 98, 128):
        audit(j, False)


if __name__ == "__main__":
    {"bit": bit, "bad": bad, "long": long}[argv[1]]()
