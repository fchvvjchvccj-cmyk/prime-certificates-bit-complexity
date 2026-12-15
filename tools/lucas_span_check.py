"""逐位时钟、所有截点、完整失败和外验首停。整模对照不向算法提供算术结果。"""
from sys import argv
from lucas_span_stack import Stream, bits
from lucas_ray_math import dickson
from lucas_ray_check import data, Limited, Fuel
from lucas_blend_stack import Machine


def field(j, cut, n):
    a, b = cut
    r = 6**(j-1)*2**a*3**b
    g = (n+1)//6//r
    t = -pow(13, -1, n) % n
    z = dickson(t, g, n)
    return z, r, dickson(z, r, n) == 1


class Audit(Stream):
    def __init__(self, *args):
        super().__init__(*args)
        self.cold = {}
        self.stage = []

    def sweep(self, *args, **keys):
        super().sweep(*args, **keys)
        self.cold[self.phase] = self.report()[-1]

    def adjacent(self, mode):
        before = self.report()[-1]
        super().adjacent(mode)
        self.stage.append(self.report()[-1]-before)

    def block(self):
        before = self.report()[-1]
        super().block()
        self.stage.append(self.report()[-1]-before)

    def update(self, u, two, three):
        before = self.report()[-1]
        t = super().update(u, two, three)
        self.stage.append(self.report()[-1]-before)
        return t


def run(j, k, mode, g, cut=(0, 0), pack=False, verbose=True):
    n, _, ok, _ = data(j)
    x, r, accept = field(j, cut, n)
    assert ok == accept
    certificate = bits(x, n.bit_length())
    pair = []
    for gen in (True, False):
        op = Audit(k, pack, g)
        proof = None if gen else certificate
        got = op.execute(bits(n), proof, mode, cut)
        assert got == ok and op.halt == 1
        assert op.out == (certificate if ok and gen else [])
        assert op.read == (1 if gen else 2)*(n.bit_length()+1)
        if not ok:
            assert op.reason == "末值"
        if verbose:
            print(j, k, mode, g, *cut, "G" if gen else "V", got, *op.report(), op.bound,
                  sorted(set(op.stage)), op.cold, flush=True)
        pair.append(op.report())
    return pair


def check_cuts():
    for k, g in [(2, 1), (2, 4), (4, 1), (4, 4)]:
        rows = {}
        for a in range(9):
            for b in range(9):
                v, w = run(8, k, "center", g, (a, b), True, False)
                rows[a, b] = v[-1], w[-1], v[-1]+w[-1]
        print("截点", k, g, len(rows), flush=True)
        for t in range(3):
            best = min(v[t] for v in rows.values())
            arg = [c for c in rows if rows[c][t] == best]
            print("最优", t, best, len(arg), arg[:4], arg[-1], flush=True)
        for c in ((0, 0), (8, 0), (0, 8), (8, 8)):
            print("边界", c, rows[c], flush=True)
        assert all(rows[a, a][0] == rows[0, 0][0] for a in range(9))


class Meter(Stream):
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


def reject():
    n = data(8)[0]
    y, r, _ = field(8, (0, 0), n)
    w = bits(y, n.bit_length())
    for word in (w, w[:-1], w+[0], [], bits(n, len(w)), [1]*len(w), bits(0, len(w))):
        op = Stream(4, False, 4)
        yes = op.execute(bits(n), word)
        assert yes == (word == w)
        t = op.report()[-1]
        print("燃料", op.reason, t, flush=True)
        try:
            Meter(t-1).execute(bits(n), word)
        except Fuel:
            pass
        else:
            raise AssertionError("提前停机")
        full = Meter(t)
        assert full.execute(bits(n), word) == yes and full.fuel == 0
    for bad in (0, 1, 2, 6**6-1, 6**8+6**4, 6**12+6**6-1, n+1):
        assert not Stream().execute(bits(bad), [1])
    total = 0
    for j in (2, 4, 5, 8, 14, 20):
        n = data(j)[0]
        for a, b in ((0, 0), (j, j), (j, 0), (0, j)):
            w, r, _ = field(j, (a, b), n)
            for y in (0, 1, 2, 3, n-1, n-2, n//2, w, (w+1) % n):
                verify = Stream(4, True, 4)
                yes = verify.execute(bits(n), bits(y, n.bit_length()), cut=(a, b))
                assert yes == (dickson(y, r, n) == 1)
                total += 1
    print("恶意与真实字段", total, flush=True)


def tests():
    for j in (2, 5, 8):
        for k, mode, g in [(2, "adj", 1), (2, "center", 1), (4, "adj", 1),
                           (4, "squares", 1), (4, "center", 1), (4, "center", 4),
                           (4, "block", 4), (2, "center", 4), (4, "block", 1)]:
            phys = run(j, k, mode, g)
            assert phys == run(j, k, mode, g, pack=True, verbose=False)
    for c in ((8, 8), (0, 8), (8, 0)):
        run(8, 4, "center", 4, c)
    # 前轮最省的生成和独验采用不同通道数。
    n = data(8)[0]
    v = Machine(2, True)
    assert v.run(bits(n)) and v.report()[-1] == 23339950
    u = Machine(4, True)
    assert u.run(bits(n), v.out) and u.report()[-1] == 11767851
    print("旧双迹", v.report(), u.report(), flush=True)


def large():
    for j in (14, 20, 32):
        for k, mode, g in [(2, "center", 4), (4, "center", 4), (4, "block", 4)]:
            v = run(j, k, mode, g, pack=True)
            if k == 4 and mode == "center" and j == 14:
                assert run(j, k, mode, g, verbose=False) == v


if __name__ == "__main__":
    {"tests": tests, "cuts": check_cuts, "large": large, "reject": reject}[argv[1]]()
