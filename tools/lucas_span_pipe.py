"""上一批回栈即预读高位，下一批正扫接管低位修正。只用固定个有界寄存器。"""
from lucas_span_stack import Stream, rot, product, bits
from lucas_span_check import Audit, field
from lucas_ray_math import dickson
from lucas_ray_check import data, Limited, Fuel
from sys import argv


def prefix(head, low, high, d, scale, rest):
    # low 和 high 是剩余低位与两端之距离的截断值。
    shift = (low+d)//rest if rest < 220000 else int(d > high)-int(-d > low)
    return divmod(head+shift, scale)


class Pipe(Stream):
    def __init__(self, *args):
        super().__init__(*args)
        self.enabled = False
        self.pending = {}
        self.cap = 220000

    def mount_span(self, digits):
        flag = super().mount_span(digits)
        count = 0

        def size(row, first):
            nonlocal count
            count = min(8, count+1)
        self.sweep(size)
        self.enabled = count == 8
        return flag

    def sweep(self, forward, reverse=None, end=None, drain=False):
        if not self.enabled:
            return super().sweep(forward, reverse, end, drain)
        old = self.pending
        self.pending = {}
        self.head = [0]*self.cols
        self.low = [0]*self.cols
        self.high = [0]*self.cols
        self.rest = 1
        todo = self.group

        def scan(row, first):
            for slot, vec in old.items():
                for i in range(self.k):
                    p = self.k*slot+i
                    vec[i], row[p] = divmod(row[p]+vec[i], 6)
            return forward(row, first)

        def back(row, first):
            nonlocal todo
            if reverse:
                reverse(row, first)
            if todo:
                self.head = [6*x+y for x, y in zip(self.head, row)]
                todo -= 1
            else:
                self.rest = min(self.cap, 6*self.rest)
                self.low = [min(self.cap, 6*x+y) for x, y in zip(self.low, row)]
                self.high = [min(self.cap, 6*x+5-y) for x, y in zip(self.high, row)]
        super().sweep(scan, back, end, drain)

    def queue(self, dst, c):
        self.pending[dst] = c
        for i, d in enumerate(c):
            assert abs(d) < self.cap
            p = dst*self.k+i
            self.top[p], self.head[p] = prefix(self.head[p], self.low[p], self.high[p],
                                               d, 6**self.group, self.rest)

    def batch(self, *jobs):
        if not self.enabled or any(len(job) != 5 for job in jobs):
            return super().batch(*jobs)
        self.batches += 1
        out = {u for u, *_ in jobs}
        assert all(l not in out and r not in out for u, l, r, *_ in jobs)
        k = self.k
        base = 6**self.group
        digits = [[base*x+y for x, y in zip(self.vec(self.top, r), self.vec(self.head, r))]
                  for u, l, r, *_ in jobs]
        pending = [[0]*k for _ in jobs]
        boot = True
        while True:
            carry = [[base*x for x in a] for a in pending]

            def step(row, first):
                for h, (dst, left, _, adjust, _) in enumerate(jobs):
                    x = self.vec(row, left)
                    if first:
                        x[0] += adjust
                    val = product(x, digits[h])
                    for i in range(k):
                        p = dst*k+i
                        z = 0 if boot else row[p]
                        carry[h][i], row[p] = divmod(base*z+val[i]+carry[h][i], 6)
            prev = more = False
            todo = 0
            skip = self.group if boot else 0
            scale = 1
            nxt = [[0]*k for _ in jobs]

            def cursor(row, first):
                nonlocal more, prev, todo, skip, scale
                if skip:
                    skip -= 1
                    prev = not skip
                    row[-2] = 0
                    return
                if prev:
                    todo = self.group
                prev = bool(row[-2]) and not boot
                row[-2] = int(todo == 1)
                if todo:
                    more = True
                    scale *= 6
                    todo -= 1
                    for h, j in enumerate(jobs):
                        nxt[h] = [6*x+y for x, y in zip(nxt[h], self.vec(row, j[2]))]
            self.sweep(step, cursor)
            for h, (dst, left, _, _, add) in enumerate(jobs):
                raw = product(self.vec(self.top, left), digits[h])
                top = [x+y for x, y in zip(raw, carry[h])]
                self.bound = max(self.bound, max(map(abs, top)))
                assert self.bound <= 80*6**self.group
                pending[h] = rot(top)
                if not more:
                    pending[h][0] += add
                    self.queue(dst, pending[h])
            if not more:
                break
            digits, base, boot = nxt, scale, False


class Compare(Pipe):
    # 下列整模读数只在对照进程执行，不参与控制和决策。
    def value(self, slot):
        assert self.packed
        n = self.n
        rows = self.b[1::2]
        radix = 6**len(rows)
        coord = self.vec(self.top, slot) if slot not in self.pending else [0]*self.k
        for row in rows:
            coord = [6*x+y for x, y in zip(coord, self.vec(row, slot))]
        if slot in self.pending:
            coord = [x+y for x, y in zip(coord, self.pending[slot])]
        return sum(t*radix**i for i, t in enumerate(coord)) % n

    def batch(self, *jobs):
        targets = [(u, (self.value(l)+d)*self.value(r)+z+(self.value(e[0]) if e else 0))
                   for u, l, r, d, z, *e in jobs]
        super().batch(*jobs)
        for u, x in targets:
            assert self.value(u) == x % self.n, (self.phase, self.batches, x, self.value(u))
        self.samples += len(jobs)


class Clock(Pipe, Audit):
    pass


class Limit(Pipe):
    def __init__(self, fuel):
        super().__init__(4, False, 4)
        self.fuel = fuel

    spend = Limited.spend

    def put(self, stack, bit):
        self.spend()
        super().put(stack, bit)

    def take(self, stack):
        self.spend()
        return super().take(stack)

    def get(self, tape):
        self.spend()
        return super().get(tape)

    def finish(self, ok):
        self.spend()
        super().finish(ok)


def run(j, k=4, g=4, mode="center", cut=(0, 0), physical=False, verbose=True):
    n, _, prime, _ = data(j)
    x, r, ok = field(j, cut, n)
    assert ok == prime
    cert = bits(x, n.bit_length())
    costs = []
    for gen in [True, False]:
        args = (bits(n), None if gen else cert, mode, cut)
        clock = Clock(k, not physical, g)
        assert clock.execute(*args) == ok
        assert clock.out == (cert if gen and ok else [])
        check = Compare(k, True, g)
        check.n, check.samples = n, 0
        assert check.execute(*args) == ok and check.out == clock.out
        assert check.report() == clock.report()
        if verbose:
            print(j, k, g, mode, *cut, "G" if gen else "V", ok, *clock.report(),
                  check.samples, sorted(set(clock.stage)), clock.cold, flush=True)
        costs.append(clock.report()[-1])
    return (*costs, sum(costs))


def tests():
    for j in (2, 4, 5, 8, 14, 20, 32):
        run(j, physical=j <= 14)
        run(j, k=2, physical=j in (5, 8))
        run(j, mode="block", physical=j == 8)
    for g in (1, 2, 3):
        run(8, g=g, physical=True)
    for mode in ("adj", "squares"):
        run(8, mode=mode, physical=True)


def cuts():
    rows = {(a, b): run(8, cut=(a, b), verbose=False) for a in range(9) for b in range(9)}
    for t in range(3):
        best = min(v[t] for v in rows.values())
        print(t, best, [c for c in rows if rows[c][t] == best], flush=True)
    assert all(x[2] >= rows[0, 0][2] for x in rows.values())


def reject():
    n = data(8)[0]
    y, r, _ = field(8, (0, 0), n)
    w = bits(y, n.bit_length())
    for word in (w, w[:-1], w+[0], [], bits(n, len(w)), [1]*len(w), bits(0, len(w))):
        op = Pipe(4, False, 4)
        yes = op.execute(bits(n), word)
        assert yes == (word == w)
        t = op.report()[-1]
        print("燃料", op.reason, t, flush=True)
        try:
            Limit(t-1).execute(bits(n), word)
        except Fuel:
            pass
        else:
            raise AssertionError("提前停机")
        full = Limit(t)
        assert full.execute(bits(n), word) == yes and full.fuel == 0
    total = 0
    for j in (2, 4, 5, 8, 14, 20, 32):
        n = data(j)[0]
        for a, b in ((0, 0), (j, j), (j, 0), (0, j)):
            w, r, _ = field(j, (a, b), n)
            for y in (0, 1, 2, 3, n-1, n-2, n//2, w, (w+1) % n):
                op = Compare(4, True, 4)
                op.n, op.samples = n, 0
                yes = op.execute(bits(n), bits(y, n.bit_length()), cut=(a, b))
                assert yes == (dickson(y, r, n) == 1)
                total += 1
    # 直接覆盖最易漏掉的负借位、正溢出和恰好到端点。
    for rest in (1296, 6**5, 6**12):
        for x in (0, 1, 35, rest//2, rest-2, rest-1):
            for h in (0, 1, 1295):
                for d in (-219999, -1296, -1, 0, 1, 1296, 219999):
                    assert prefix(h, min(220000, x), min(220000, rest-1-x), d, 1296, min(220000, rest)) == (
                        divmod((h*rest+x+d)//rest, 1296))
    print("字段", total, flush=True)


if __name__ == "__main__":
    {"tests": tests, "cuts": cuts, "reject": reject}[argv[1]]()
