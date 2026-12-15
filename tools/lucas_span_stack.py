"""以同样的二进制双栈动作比较二列和四列。宿主仅用来列出有限控制的转换。"""
from collections import Counter
from lucas_blend_stack import Machine, Stop, bits


def rot(c):
    # 最高坐标乘 H 后回到第零列并在中间列减一次。
    a = [c[-1]]+c[:-1]
    a[len(c)//2] -= c[-1]
    return a


def product(a, b):
    if len(a) == 2:
        x, y = a
        u, v = b
        return [x*u+y*v, x*v+y*u-y*v]
    x, y, z, t = a
    u, v, w, h = b
    c4, c5, c6 = y*h+z*w+t*v, z*h+t*w, t*h
    return [x*u+c4-c6, x*v+y*u+c5, x*w+y*v+z*u-c4+2*c6, x*h+y*w+z*v+t*u-c5]


class Stream(Machine):
    def __init__(self, width=4, packed=False, group=1):
        super().__init__(2, True)
        assert width in (2, 4)
        self.k = width
        self.group = group
        assert group in (1, 2, 3, 4)
        self.cols = 6*width
        self.width = 3*self.cols+2
        self.top = [0]*self.cols
        self.packed = packed
        self.reason = ""
        self.bound = 0
        self.cost = Counter()

    def put(self, stack, bit):
        super().put(stack, bit)
        self.peak = max(self.peak, self.push-self.pop)

    def pack(self, dst, row):
        if not self.packed:
            return super().pack(dst, row)
        # 仅作加速复算。整行载荷视为定长位串，行首仍用逐位动作。
        dst.append(tuple(row))
        self.push += self.width
        self.put(dst, 1)

    def unpack(self, src):
        if not self.packed:
            return super().unpack(src)
        self.pop += self.width
        return list(src.pop())

    def fail(self, reason):
        self.reason = reason
        self.finish(False)

    def mount_span(self, digits):
        residue = self.mount(iter(digits))
        if self.k == 4:
            parity = False

            def trim(row, first):
                nonlocal parity
                parity = not parity
                return parity
            self.sweep(trim)
        # 仅判断是否是 j=2，以便小宽度时补做整理。
        self.tiny = False
        count = 0

        def size(row, first):
            nonlocal count
            count = min(count+1, 9)
        self.sweep(size)
        self.tiny = count == 8//self.k
        self.group = min(self.group, max(1, count//2))
        return residue

    def vec(self, row, u):
        return row[u*self.k:(u+1)*self.k]

    def store(self, row, u, v):
        row[u*self.k:(u+1)*self.k] = v

    def line(self, *jobs):
        # 先同时计算，再折回跨列进位。常量只在第一行加一次。
        k = self.k
        c = [[t]+[0]*(k-1) for _, _, t in jobs]

        def act(row, first):
            old = row[:]
            for h, (u, terms, _) in enumerate(jobs):
                for i in range(k):
                    total = c[h][i]+sum(a*old[s*k+i] for a, s in terms)
                    c[h][i], row[u*k+i] = divmod(total, 6)
        self.sweep(act)
        old = self.top[:]
        for h, (u, terms, _) in enumerate(jobs):
            self.store(self.top, u, [c[h][i]+sum(a*old[s*k+i] for a, s in terms) for i in range(k)])
        self.fold([t[0] for t in jobs])

    def fold(self, dest):
        k = self.k
        carry = [rot(self.vec(self.top, s)) for s in dest]

        def act(row, first):
            for u, a in zip(dest, carry):
                for i in range(k):
                    a[i], row[u*k+i] = divmod(row[u*k+i]+a[i], 6)
        self.sweep(act)
        for u, a in zip(dest, carry):
            self.store(self.top, u, a)

    def batch(self, *jobs):
        # 参数依次为输出、左因子、右因子、左因子常量修正、末项常量及可选加数槽。
        k = self.k
        self.batches += 1
        out = [t[0] for t in jobs]
        assert all(j[1] not in out and j[2] not in out for j in jobs)
        digits = [self.vec(self.top, j[2]) for j in jobs]
        pending = [[0]*k for j in jobs]
        base = 1
        boot = True
        while True:
            carry = [[base*x for x in a] for a in pending]

            def step(row, first):
                for h, (dst, left, _, adjust, *_) in enumerate(jobs):
                    x = self.vec(row, left)
                    if first:
                        x[0] += adjust
                    val = product(x, digits[h])
                    for i in range(k):
                        p = dst*k+i
                        z = 0 if boot else row[p]
                        carry[h][i], row[p] = divmod(base*z+val[i]+carry[h][i], 6)

            more = False
            prev = False
            todo = 0
            scale = 1
            nxt = [[0]*k for j in jobs]

            def cursor(row, first):
                nonlocal prev, more, scale, todo
                if (first if boot else prev):
                    todo = self.group
                prev = bool(row[-2])
                row[-2] = int(todo == 1)
                if todo:
                    more = True
                    scale *= 6
                    todo -= 1
                    for h, j in enumerate(jobs):
                        nxt[h] = [6*x+y for x, y in zip(nxt[h], self.vec(row, j[2]))]
            self.sweep(step, cursor)
            for h, (dst, left, *_) in enumerate(jobs):
                raw = product(self.vec(self.top, left), digits[h])
                top = [x+y for x, y in zip(raw, carry[h])]
                self.bound = max(self.bound, max(map(abs, top)))
                assert self.bound <= 200000
                pending[h] = rot(top)
                self.store(self.top, dst, top)
            if not more:
                break
            digits, boot, base = nxt, False, scale
        for h, job in enumerate(jobs):
            pending[h][0] += job[4]

        def final(row, first):
            for h, (dst, _, _, _, _, *extra) in enumerate(jobs):
                for i in range(k):
                    p = dst*k+i
                    z = row[extra[0]*k+i] if extra else 0
                    pending[h][i], row[p] = divmod(row[p]+pending[h][i]+z, 6)
        self.sweep(final)
        for h, (dst, _, _, _, _, *extra) in enumerate(jobs):
            v = self.vec(self.top, extra[0]) if extra else [0]*k
            self.store(self.top, dst, [x+y for x, y in zip(v, pending[h])])
        if self.tiny or any(len(j) > 5 for j in jobs):
            self.fold(out)
        if self.tiny:
            self.fold(out)
        assert all(max(map(abs, self.vec(self.top, s))) <= 2 for s in out)

    def modulus(self, u):
        k = self.k

        def write(row, first):
            self.store(row, u, [5]*(k//2)+[0]*(k//2))
        self.sweep(write)
        self.store(self.top, u, [0]*(k-1)+[1])

    def shift_n(self, u, values, write=False):
        # 左到右逐列传递，等价于同时试 x+v*n，最后一个字给出符号。
        k = self.k
        carry = {v: -v for v in values}
        for i in range(k):
            if i == k//2:
                for v in carry:
                    carry[v] += v

            def act(row, first):
                old = row[u*k+i]
                for v in carry:
                    carry[v], rem = divmod(old+carry[v], 6)
                    if write:
                        row[u*k+i] = rem
            self.sweep(act)
            for v in carry:
                carry[v] += self.top[u*k+i]
        for v in carry:
            carry[v] += v
        if write:
            self.store(self.top, u, [0]*(k-1)+[carry[values[0]]])
        return carry

    def canonical(self, u):
        end = self.shift_n(u, range(-12, 13))
        v = min(v for v in end if end[v] >= 0)
        assert v > -12
        self.shift_n(u, [v], True)

    def divide(self, u, d, count=False, write=True):
        k = self.k
        top = self.top[(u+1)*k-1]
        q, rem = divmod(top, d)
        if write:
            self.top[(u+1)*k-1] = q
        nonzero = bool(q)
        for i in reversed(range(k)):
            def act(row, first):
                nonlocal rem, nonzero
                q, rem = divmod(6*rem+row[u*k+i], d)
                nonzero |= bool(q)
                if write:
                    row[u*k+i] = q
            self.sweep(lambda *_: None, act)
        return nonzero if count else rem

    def const_div(self, u, d, nmod):
        self.canonical(u)
        rem = self.divide(u, d, write=False)
        q = next(z for z in range(d) if (rem+z*nmod) % d == 0)
        self.shift_n(u, [q], True)
        assert self.divide(u, d) == 0

    def bit_div(self, u, emit):
        # 每列除二的入口余数只由更高一列的最低位决定。正扫读出，再反扫同步除。
        regs = (4, u) if emit else (4,)
        rem = {}
        k = self.k
        nz = False

        def gather(row, first):
            nonlocal nz
            if first:
                for t in regs:
                    p = (t+1)*k-1
                    rem[t] = [r % 2 for r in self.vec(row, t)[1:]]+[self.top[p] % 2]
                    self.top[p] //= 2
                nz = bool(self.top[5*k-1])

        def halve(row, first):
            nonlocal nz
            for t in regs:
                for i in range(k):
                    p = t*k+i
                    row[p], rem[t][i] = divmod(6*rem[t][i]+row[p], 2)
                    if t == 4:
                        nz |= bool(row[p])
        self.sweep(gather, halve)
        if emit:
            self.out.append(rem[u][0])
            self.write += 1
        return nz

    def field_io(self, u, tape=None):
        self.modulus(4)
        if tape is not None:
            self.put(self.a, 0)
        more = True
        while more:
            if tape is not None:
                bit = self.get(tape)
                if bit is None:
                    self.fail("短字段")
                self.put(self.a, bit)
                self.put(self.a, 1)
            more = self.bit_div(u, tape is None)
        if tape is None:
            return
        if self.get(tape) is not None:
            self.fail("尾长")
        self.line((u, [], 0))
        while self.take(self.a):
            t = self.vec(self.top, u)
            c = [self.take(self.a)]+[2*z for z in t[:-1]]

            def add(row, first):
                for i in range(self.k):
                    c[i], row[u*self.k+i] = divmod(2*row[u*self.k+i]+c[i], 6)
            self.sweep(add)
            c[-1] += 2*t[-1]
            self.store(self.top, u, c)
        self.shift_n(u, [0], True)
        if self.shift_n(u, [-1])[-1] >= 0:
            self.fail("非规范")

    def adjacent(self, mode):
        if mode == "squares":
            self.line((4, [(1, 0), (1, 1)], 0))
            self.batch((2, 0, 0, 0, -2), (3, 4, 4, 0, 0))
            self.line((3, [(1, 3), (168, 2)], -338))
        elif mode == "adj":
            self.batch((2, 0, 0, 0, -2), (3, 1, 0, 0, 1))
        else:
            self.batch((2, 0, 0, 0, -2), (3, 1, 0, 0, 0))
        self.batch((4, 2, 2, 0, 0))
        self.batch((0, 4, 2, -3, 0), (1, 4, 3, -1, 0, 2) if mode in ("adj", "squares")
                   else (1, 4, 3, -1, 0))

    def block(self):
        # 两层联合。先计算九倍及其伴随，再做两次二倍。
        self.batch((2, 0, 0, 0, 0))
        self.batch((3, 2, 2, 0, 0))
        self.line((4, [(1, 3), (-4, 2)], 0))
        self.batch((3, 4, 4, 0, 0), (5, 4, 2, 0, 0))
        self.line((2, [(1, 3), (-1, 5), (7, 4), (-2, 2)], 9),
                  (4, [(1, 3), (1, 5), (3, 4), (2, 2)], 1))
        self.batch((3, 2, 0, 0, 0), (5, 4, 1, 0, 0))
        self.batch((2, 3, 3, 0, -2), (4, 3, 5, 0, 0))
        self.batch((0, 2, 2, 0, -2), (1, 2, 4, 0, 0))

    def indices(self, skip=0, first_part=False):
        # 运行至多 j 次，skip 是预先固定的协议常数。计数标在最后一轨。
        parity = 0
        left = skip

        def init(row, first):
            nonlocal parity, left
            use = self.k == 4 or not parity
            row[-1] = int(use and (bool(left) == first_part))
            if use and left:
                left -= 1
            parity ^= 1
        self.sweep(init)
        while True:
            found = False

            def take(row, first):
                nonlocal found
                if row[-1] and not found:
                    row[-1] = 0
                    found = True
            self.sweep(take)
            if not found:
                return
            yield None

    def tail(self, source, a, b, verify):
        # 截点由 u、v 两个固定偏移指定，外验指数为 2^(j-1+u)3^(j-1+v)。
        t = source
        if verify:
            for _ in self.indices(1):
                t = self.update(t, True, True)
        left = abs(a-b)
        for _ in self.indices(max(a, b) if verify else min(a, b), verify):
            if not verify and left:
                t = self.update(t, a < b, b < a)
                left -= 1
            elif verify:
                # 按有限控制中的前缀计数器取额外的二部和三部。
                t = self.update(t, a > 0, b > 0)
                a, b = max(0, a-1), max(0, b-1)
            else:
                t = self.update(t, True, True)
        return t

    def update(self, u, two, three):
        v = 2 if u == 0 else 0
        if two:
            self.batch((v, u, u, 0, -2))
            u, v = v, (2 if v == 0 else 0)
        if three:
            self.batch((3, u, u, 0, 0))
            self.batch((v, 3, u, -3, 0))
            u = v
        return u

    def execute(self, digits, proof=None, mode="center", cut=(0, 0)):
        gen = proof is None
        assert mode in ("center", "adj", "squares", "block")
        a, b = cut
        try:
            flag = self.mount_span(digits)
            nmod = 19 if flag == 10 else 11
            if gen:
                self.phase = "起点"
                self.line((0, [], -1))
                self.const_div(0, 13, nmod)
                self.line((1, [(-1, 0)], -26 if mode in ("adj", "squares") else -52))
                self.phase = "长投影"
                for _ in self.indices():
                    if mode == "block":
                        self.block()
                    else:
                        self.adjacent(mode)
                        self.adjacent(mode)
                self.phase = "取邻项"
                if mode in ("adj", "squares"):
                    self.const_div(1, 13, nmod)
                else:
                    self.line((1, [(1, 1), (-1, 0)], 0))
                    self.const_div(1, 26, nmod)
                self.phase = "至截点"
                t = self.tail(1, a, b, False)
                self.phase = "保存"
                self.line((5, [(1, t)], 0))
                self.canonical(5)
            else:
                self.phase = "字段"
                self.field_io(5, iter(proof))
            self.phase = "终检"
            u = self.tail(5, a, b, True)
            self.canonical(u)
            good = not any(self.vec(self.top, u))

            def check(row, first):
                nonlocal good
                good &= self.vec(row, u) == [int(first)]+[0]*(self.k-1)
            self.sweep(check)
            if not good:
                self.fail("末值")
            if gen:
                self.phase = "输出"
                self.field_io(5)
            self.finish(True)
        except Stop as halted:
            assert self.halt == 1 and (not self.out or halted.args[0])
            if not self.packed:
                assert self.push-self.pop == len(self.a)+len(self.b)
            return halted.args[0]
