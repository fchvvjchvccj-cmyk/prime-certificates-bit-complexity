"""同组宽对照。每个高组只乘仍活的后缀，消费后的输入列不再进栈。"""
from sys import argv

from lucas_span_stack import product, rot
from lucas_split_stack import Split, Observe, StopAt, Fuel, data, field, bits, dickson, formula


class Triangle(Split):
    special = closing = False
    previous = None

    def pack(self, dst, row):
        if not self.special or (dst is self.b and self.closing):
            return super().pack(dst, row)
        dead = row[-2] == 2
        active = self.keep if dead else self.target
        w = (6**len(active)-1).bit_length()
        if self.packed:
            dst.append(tuple(row[i] for i in active)+(row[-1],))
            self.push += w+1
        else:
            self.put(dst, row[-1])
            t = 0
            for i in reversed(active):
                assert 0 <= row[i] < 6
                t = 6*t+row[i]
            for k in reversed(range(w)):
                self.put(dst, (t >> k) & 1)
        # 原来的游标位移到行首，先给出载荷长度。
        self.put(dst, int(dead))
        self.put(dst, 1)

    def unpack(self, src):
        if not self.special or (src is self.b and self.boot):
            return super().unpack(src)
        dead = self.take(src)
        active = self.keep if dead else self.target
        w = (6**len(active)-1).bit_length()
        row = [0]*(self.cols+2)
        if self.packed:
            data = src.pop()
            self.pop += w+1
            for i, v in zip(active, data):
                row[i] = v
            row[-1] = data[-1]
        else:
            t = sum(self.take(src) << k for k in range(w))
            for i in active:
                t, row[i] = divmod(t, 6)
            assert t == 0
            row[-1] = self.take(src)
        row[-2] = dead*(1 if src is self.b else 2)
        return row

    def batch(self, *jobs):
        if not self.enabled:
            return super().batch(*jobs)
        mix = self.mix
        self.mix = None
        if self.phase != self.previous:
            # 阶段间付一次定位，阶段内的上一批回程直接预告最高组。
            todo = self.group

            def prime(row, first):
                nonlocal todo
                row[-2] = int(todo > 0)
                todo = max(0, todo-1)
            self.sweep(lambda *_: None, prime)
            self.previous = self.phase
        self.batches += 1
        keep = {x[0] for x in jobs}
        if self.gen and self.phase.startswith("终检"):
            keep.add(5)
        if self.phase == "终检三" and 3 in keep:
            keep.add(jobs[0][1])
        if self.phase == "起点":
            keep = set(range(4))
        self.keep = tuple(i for i in self.active if i//4 in keep)
        regs = {v for _, x, y, _, _ in jobs for v in (x, y)}
        base = 6**self.group
        digits = {v: [base*x+y for x, y in zip(self.vec(self.top, v), self.vec(self.head, v))]
                  for v in regs}
        pending = [[0]*4 for _ in jobs]
        self.boot = self.special = True
        while True:
            hit = False
            carry = [[base*x for x in a] for a in pending]

            def scan(row, first):
                nonlocal hit
                if first:
                    self.closing = row[-2] == 1
                    if self.closing and mix is not None:
                        self.start_sub()
                t = self.digit() if self.closing and mix is not None else [0]*4
                marker = row[-2]
                for h, (dst, x, y, adj, add) in enumerate(jobs):
                    a, b = digits[x][:], digits[y]
                    if marker == 0:
                        left = self.vec(row, x)
                        if first:
                            left[0] += adj
                        val = [i+k for i, k in zip(product(left, b), product(self.vec(row, y), a))]
                    elif marker == 1 and not hit:
                        if first:
                            a[0] += adj
                        val = product(a, b)
                    else:
                        val = [0]*4
                    if first and self.closing:
                        val[0] += add
                    for i in range(4):
                        p = 4*dst+i
                        v = val[i]+carry[h][i]-(t[i] if dst == mix else 0)
                        if not self.boot:
                            v += base*row[p]
                        carry[h][i], row[p] = divmod(v, 6)
                if marker:
                    hit = True
                    row[-2] = 2

            todo, scale = self.group, 1
            nxt = {v: [0]*4 for v in regs}

            def back(row, first):
                nonlocal todo, scale
                if self.closing:
                    row[-2] = int(todo > 0)
                    todo = max(0, todo-1)
                elif row[-2] == 0 and todo:
                    todo -= 1
                    scale *= 6
                    row[-2] = 2
                    for v in regs:
                        nxt[v] = [6*x+y for x, y in zip(nxt[v], self.vec(row, v))]
            self.sweep(scan, back)
            assert hit
            for h, (dst, *_) in enumerate(jobs):
                assert max(map(abs, carry[h])) <= 80*6**self.group
                pending[h] = rot(carry[h])
                if self.closing:
                    self.queue(dst, pending[h])
            if self.closing:
                break
            assert scale > 1
            digits, base, self.boot = nxt, scale, False
        self.special = self.closing = False
        self.mix = mix


class Check(Observe, Triangle):
    pass


class Meter(Triangle, StopAt):
    pass


def predict(j, n, gen, ok):
    def w(d):
        return (6**(4*d)-1).bit_length()+3

    def scan(d):
        return 4+4*j*w(d)

    g = 8 if j >= 16 else 4
    q = (j+g-1)//g

    def delta(d, kept):
        diff = w(d)-w(kept)
        # 前后两端全帧。每组的去程及非末组的回程均使用缩窄帧。
        a = -sum(min(i*g, j)*diff for i in range(1, q+1))
        b = -sum(min(i*g, j)*diff for i in range(2, q+1))
        return 2*(a+b)+2*j*diff

    total = formula(j, n, gen, ok)
    if gen:
        h = (6**(3*j)+6**j).bit_length()-j
        total += 2*scan(4)+scan(2)+delta(4, 4)+(h-1)*delta(4, 2)+j*delta(2, 1)
    d = 4 if gen else 3
    total += scan(d)+scan(d-1)
    total += (j-1)*(delta(d, d-1)+delta(d, d-2)+delta(d-1, d-2))
    if gen:
        total += delta(4, 2)-delta(4, 3)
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
            assert v.samples > 0
            assert v.report()[-1] == predict(j, n, word is None, ok), (
                v.report()[-1], predict(j, n, word is None, ok))
        if physical:
            z = Triangle(4, False, 4)
            assert z.execute(bits(n), word) == ok and z.out == v.out
            assert z.report() == v.report()
        print(j, "G" if word is None else "V", ok, *v.report(), v.samples,
              v.stages, '旧步数', formula(j, n, word is None, ok) if j >= 8 else 0, flush=True)


def fuel(x, w, expected):
    op = Triangle(4, False, 4)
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
            assert Triangle(4, True, 4).execute(bits(n), bits(u, n.bit_length())) == (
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
