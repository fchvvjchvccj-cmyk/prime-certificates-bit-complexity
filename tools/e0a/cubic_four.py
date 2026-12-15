"""复用 LucasExactSquare.shanks 的零参数特化，保留原排程作逐项对照。"""
from random import Random
import cubic_gate as cg
from cubic_panel import Panel, N0


class Four(Panel):
    def ring(self, u, v=None):
        a, b, c = u
        n = self.n
        if v is None:
            k, h = (a+c) % n, (2*c) % n
            p = self.mul(c, c)
            q = self.mul(b, (k+h) % n)
            r = self.mul(k, (a-b-c) % n)
            s = self.mul((k+b) % n, (b+h) % n)
            self.tick('ring-add', 7+6)
            return (r+q+p) % n, (2*q+p) % n, (s-q+p) % n
        x, y, z = v
        aa, bb, cc = self.mul(a, x), self.mul(b, y), self.mul(c, z)
        d = self.mul((a+b) % n, (x+y) % n)-aa-bb
        e = self.mul((a+c) % n, (x+z) % n)-aa-cc
        f = self.mul((b+c) % n, (y+z) % n)-bb-cc
        self.tick('ring-add', 6+6+9)
        return (aa+f) % n, (d+cc+3*f) % n, (e+bb+3*cc) % n


def demo():
    rng = Random(1213)
    cg.t = 0
    for n in (2, 3, 9, 49, 87, 1537, 1073807435, N0):
        cg.n = n
        g = Four(n, 27)
        for _ in range(100):
            u, v = [tuple(rng.randrange(n) for _ in range(3)) for _ in range(2)]
            assert g.ring(u) == cg.mul(u, u)
            assert g.ring(u, v) == cg.mul(u, v)
    for width in (1, 4, 27):
        gen = Four(N0, width)
        ok, c = gen.run()
        assert ok and Panel(N0, width).run() == (ok, c)
        print(width, sum(gen.ops.values()), gen.peak, gen.ops, gen.cost)
    ver = Four(N0, 27)
    assert ver.run(c) == (True, [])
    print('verify', sum(ver.ops.values()), ver.peak, ver.ops, ver.cost)
    for bad in [[], c[:-1], c+[0], [1]*93, [0]*93, c+[0]*999]:
        g = Four(N0, 27)
        assert g.run(bad) == (False, []) and g.ops == ver.ops
    g = Four(1073807435, 27)
    assert g.run(c) == (False, []) and g.ops == ver.ops


if __name__ == '__main__':
    demo()
