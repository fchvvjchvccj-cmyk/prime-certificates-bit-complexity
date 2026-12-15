"""冷建帧只载一列，输入输出仅保留两槽。换帧本身也是付费往返。"""
from sys import argv
from lucas_span_stack import Stream, bits
from lucas_span_pipe import Pipe, Clock, Compare, Limit, Fuel, field, data, dickson


class Narrow(Pipe):
    def __init__(self, *args):
        super().__init__(*args)
        self.active = self.target = (0,)

    def pack(self, dst, row):
        self.width = 3*len(self.target)+2
        super().pack(dst, [row[i] for i in self.target]+row[-2:])

    def unpack(self, src):
        active = self.active if src is self.b else self.target
        size = self.cols
        self.cols = len(active)
        self.width = 3*len(active)+2
        raw = super().unpack(src)
        self.cols = size
        full = [0]*size+raw[-2:]
        for i, x in zip(active, raw):
            full[i] = x
        return full

    def sweep(self, *args, **kwargs):
        if self.phase == "入口":
            return super().sweep(*args, **kwargs)
        if self.phase in ("输出", "字段"):
            slots = (4, 5)
        elif self.phase == "终检":
            slots = (0, 2, 3, 5)
        elif self.phase == "保存" or self.mode == "block":
            slots = range(6)
        else:
            slots = range(5)
        self.target = tuple(u*self.k+i for u in slots for i in range(self.k))
        if self.active != self.target:
            super().sweep(lambda *_: None)
            self.active = self.target
            self.top = [x if i in self.active else 0 for i, x in enumerate(self.top)]
        super().sweep(*args, **kwargs)

    def execute(self, digits, proof=None, mode="center", cut=(0, 0)):
        self.mode = mode
        return super().execute(digits, proof, mode, cut)


class Timing(Narrow, Clock):
    pass


class Readout(Narrow, Compare):
    def value(self, slot):
        rows = self.b[1::2]
        radix = 6**len(rows)
        coord = self.vec(self.top, slot) if slot not in self.pending else [0]*self.k
        for row in rows:
            expanded = [0]*self.cols
            for c, i in enumerate(self.active):
                expanded[i] = row[c]
            coord = [6*x+y for x, y in zip(coord, self.vec(expanded, slot))]
        if slot in self.pending:
            coord = [x+y for x, y in zip(coord, self.pending[slot])]
        return sum(t*radix**i for i, t in enumerate(coord)) % self.n


class StopAt(Narrow, Limit):
    def __init__(self, fuel):
        Limit.__init__(self, fuel)
        self.active = self.target = (0,)

        meter = self

        class Tape(list):
            def append(self, value):
                meter.spend()
                super().append(value)

        self.out = Tape()


def run(j, k=4, g=4, mode="center", cut=(0, 0), physical=False, verbose=True):
    n, _, prime, _ = data(j)
    x, r, ok = field(j, cut, n)
    assert ok == prime
    cert = bits(x, n.bit_length())
    costs = []
    for gen in (True, False):
        args = (bits(n), None if gen else cert, mode, cut)
        clock = Timing(k, not physical, g)
        assert clock.execute(*args) == ok
        assert clock.out == (cert if gen and ok else [])
        check = Readout(k, True, g)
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
        for k in (2, 4):
            run(j, k=k, physical=j <= 8 or (j == 14 and k == 4))
    for mode in ("adj", "squares", "block"):
        run(8, mode=mode, physical=True)
    run(8, g=1, physical=True)
    run(8, cut=(8, 8), physical=True)


def cuts():
    for k in (2, 4):
        rows = {(a, b): run(8, k=k, cut=(a, b), verbose=False) for a in range(9) for b in range(9)}
        for t in range(3):
            best = min(v[t] for v in rows.values())
            print(k, t, best, [c for c in rows if rows[c][t] == best], flush=True)
        assert all(x[2] >= rows[0, 0][2] for x in rows.values())


def reject():
    n = data(8)[0]
    y, r, _ = field(8, (0, 0), n)
    w = bits(y, n.bit_length())
    for word in (None, w, w[:-1], w+[0], [], bits(n, len(w)), [1]*len(w), bits(0, len(w))):
        op = Narrow(4, False, 4)
        yes = op.execute(bits(n), word)
        assert yes == (word is None or word == w)
        t = op.report()[-1]
        print("燃料", op.reason, t, flush=True)
        try:
            StopAt(t-1).execute(bits(n), word)
        except Fuel:
            pass
        else:
            raise AssertionError("提前停机")
        full = StopAt(t)
        assert full.execute(bits(n), word) == yes and full.fuel == 0
    total = 0
    for j in (2, 4, 5, 8, 14, 20, 32):
        n = data(j)[0]
        for a, b in ((0, 0), (j, j), (j, 0), (0, j)):
            w, r, _ = field(j, (a, b), n)
            for y in (0, 1, 2, 3, n-1, n-2, n//2, w, (w+1) % n):
                op = Readout(4, True, 4)
                op.n, op.samples = n, 0
                yes = op.execute(bits(n), bits(y, n.bit_length()), cut=(a, b))
                assert yes == (dickson(y, r, n) == 1)
                total += 1
    print("字段", total, flush=True)


if __name__ == "__main__":
    {"tests": tests, "cuts": cuts, "reject": reject}[argv[1]]()
