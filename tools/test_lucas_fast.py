"""四乘积、五点、动态参数、进位筛和窄帧回归。"""
from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random
import unittest

import lucas_fast as f
from lucas_fast import ref, N, P, W
from test_lucas_cubic_share import Stack


def local4(u, n):
    # 五个标量槽，允许覆写。先形成 S 的两个因子，随后恢复 a 和 b。
    a, b, c = u
    a = (a+b+4*c) % n
    b = (b+2*c) % n
    s = a*b % n
    b = (b-2*c) % n
    a = (a-b) % n
    q = a*b % n
    a = (a-4*c) % n
    b = (2*a-b) % n
    a = a*b % n
    c = c*c % n
    b = 3*c % n
    s = 2*(s-q-b) % n
    a = (a+q+2*c) % n
    q = (4*q+10*c) % n
    return a, q, s


def fast5(u, v, n, t):
    a, b, c = u
    x, y, z = v
    h = a*x
    p = (a+b+c)*(x+y+z)
    r = (a-b+c)*(x-y+z)
    e = c*z
    s = p+r-2*h-2*e
    d = p-r
    g = (a+2*b+4*c)*(x+2*y+4*z)-h-16*e-2*s-d
    return ((6*h+g+t*6*e) % n, (3*d-g+(t+3)*g+(t*t+3*t+1)*6*e) % n,
            (3*s+t*g+(t*t+t+3)*6*e) % n)


class Thin(Stack):
    def __init__(self, width, n, x, y):
        self.width = width
        self.rows = n.bit_length()+1
        self.frame = (width+1)*self.rows+1
        self.a, self.b = [0], []
        self.ops = self.bit = 0
        for i in reversed(range(self.rows)):
            self.a.extend([0]*(width-3)+[(u >> i) & 1 for u in (y, x, n)]+[1])

    def scan(self, forward, backward):
        begin = self.ops
        for src, dst, act in ((self.a, self.b, forward), (self.b, self.a, backward)):
            dst.append(0)
            self.ops += 1
            for i in range(self.rows):
                assert src.pop() == 1
                row = [src.pop() for _ in range(self.width)]
                act(row, i == 0)
                dst.extend(reversed(row))
                dst.append(1)
                self.ops += 2*(self.width+1)
            assert src.pop() == 0 and not src and len(dst) == self.frame
            self.ops += 1
        assert self.ops-begin == 4*self.frame

    def value(self):
        return sum(self.a[-2-i*(self.width+1)-3] << i for i in range(self.rows))


class Check(unittest.TestCase):
    def tearDown(self):
        ref.n, ref.t = N, 1

    def test_products(self):
        rand = Random(2812)
        for n, t in product((2, 3, 4, 5, 6, 9, 21, 27, 35, 49, 67, 125, 1425, 1537, N),
                            (-3, -2, 0, 1, 2, 7)):
            ref.n, ref.t = n, t
            for _ in range(50):
                u, v = (tuple(rand.randrange(n) for _ in range(3)) for _ in range(2))
                a, b, c = u
                x, y, z = ref.mul(u, u)
                p, q = c*c, b*(a+(t+3)*c)
                r, s = a*((t+3)*a-2*b), (a+b+(3*t+1)*c)*(b+2*c)
                self.assertEqual((r+2*q+t*(t+3)*p-(t+3)*x) % n, 0)
                self.assertEqual((2*q+(t*t+3*t+1)*p-y) % n, 0)
                self.assertEqual((s-q+(t*t-5*t+1)*p-z) % n, 0)
                h = t*c
                square, cross = (h+c)**2, h*c
                third = (a+h+c)*(a-b-h-c)
                self.assertEqual(((third+q+square+cross) % n, (2*q+square+cross) % n,
                                  (s-q+square-7*cross) % n), (x, y, z))
                self.assertEqual(fast5(u, v, n, t), tuple(6*i % n for i in ref.mul(u, v)))
                if t == 1:
                    self.assertEqual(local4(u, n), tuple(2*i % n for i in (x, y, z)))
            if gcd(n, 6) > 1:
                j = n//gcd(n, 6)
                self.assertNotEqual(j, 0)
                self.assertEqual(fast5((j, 0, 0), ref.ONE, n, t), (0, 0, 0))
        self.assertEqual(local4((2, 0, 0), 8), (0, 0, 0))

    def test_digits(self):
        for a, b in product(range(-53, 54), repeat=2):
            w = f.digits(a, b)
            x = y = 0
            for i in w:
                s, t = f.UNITS[i] if i >= 0 else (0, 0)
                x, y = 2*x+s, 2*y+t
            self.assertEqual((x, y), (a, b))
            self.assertLessEqual(len(w), (f.norm(a, b).bit_length()+1)//2+3)
        for j in range(3):
            c = f.Fast(4)
            c.sparse(c.load((23, 47, 82)), (c.op("read", data=33), 1, 0), j)

    def test_dynamic(self):
        # 多项式形式非常值，但在五个有限域点都特化到有根的同一个参数。
        for x in range(5):
            t = (x**5-x+1) % 5
            self.assertEqual((1-t-(t+3)-1) % 5, 0)
        for x in range(1, 100):
            t = (x**3-3*x-1)*pow(x*x+x, -1, 101) % 101
            self.assertEqual((x**3-t*x*x-(t+3)*x-1) % 101, 0)
        n = 1537
        self.assertEqual(29*53, n)
        self.assertEqual((29 % 7, 53 % 13), (1, 1))
        self.assertTrue(all(p % 91 not in {pow(n, j, 91) for j in range(3)} for p in (29, 53)))

    def test_singer(self):
        for n, t in ((7, 0), (23, 3), (67, 3)):
            ref.n, ref.t = n, t
            order = n*n+n+1
            for d in range(1, order+1):
                if order % d:
                    continue
                cosets = {}
                for s in [(i, 1, 0) for i in range(n)]+[ref.ONE]:
                    v = ref.power(s, order//d)
                    scale = pow(next(i for i in v if i), -1, n)
                    key = tuple(i*scale % n for i in v)
                    cosets[key] = cosets.get(key, 0)+1
                self.assertEqual(sum(k*(k-1) for k in cosets.values()), order//d-1)
                count = cosets[ref.ONE]-1
                self.assertLessEqual(abs(d*count-n), d*(n**0.5+1))

    def test_screen(self):
        g = P[2:]
        f0 = prod(g)
        a, b = f.factor(g)
        z = f0*f0
        trips, rows = f.terminal(g)
        self.assertEqual(trips, 3467)
        for (count, depth), (u, v, s) in zip(rows, (
                (a, b, (a+b*N) % z), (1, 1, (pow(N, -1, z)+N*N) % z))):
            for offset in range(0, count, W):
                active = (1 << min(W, count-offset))-1
                for p in f.SMALL[:depth]:
                    squares = {i*i % p for i in range(p)}
                    residue = (s+((u+v-s) % 2+2*offset)*z) % p
                    for i in range(W):
                        if (residue**2-4*u*v*N) % p not in squares:
                            active &= ~(1 << i)
                        residue = (residue+2*z) % p
                self.assertFalse(active)

    def test_unknown(self):
        # 旧种子 4 和 5 各缺一项，两条不同实际阶的路径都应通过。
        for seed, order, missing in ((4, 13, 7), (5, 7, 13)):
            self.assertEqual(f.start(4, P).collect(seed, {}), (missing,))
            g = f.start(7, f.ROUGH)
            points = {}
            self.assertFalse(g.collect(seed, points))
            u = g.raw(points[91])
            self.assertTrue(any(u[1:]))
            self.assertFalse(any(ref.power(u, order)[1:]))
            self.assertTrue(any(ref.power(u, missing)[1:]))
            _, gen, ver = f.sample(7, f.ROUGH, [seed], (88, 40), True)
            self.assertEqual((gen["coins"], ver["bits"]), (212, 8946))

    def test_subsets(self):
        group = P[:5]
        for ver in (0, 4, 5):
            # 只在全树上改变首轮缺集标记。
            g = P
            mass = Fraction(0)
            seen = Fraction(0)
            def visit(side):
                if len(side) == 1:
                    return Fraction(2, side[0]) if side[0] in group else 0
                k = f.cut(ver, side)[1]
                a, b = side[:k], side[k:]
                return sum(visit(part)+f.link(ver, other)[0]*(1-prod(
                    Fraction(p-1, p) for p in part if p in group))
                    for part, other in ((a, b), (b, a)))
            for flags in product((0, 1), repeat=len(group)):
                d = {p for p, j in zip(group, flags) if j}
                w = prod(Fraction(1 if p in d else p-1, p) for p in group)
                seen += w*f.branch(ver, g, d)
                mass += w
            self.assertEqual(mass, 1)
            self.assertEqual(visit(g), seen)

    def test_stack(self):
        for width in (40, 88):
            s = Thin(width, N, N-13, N-17)
            self.assertEqual(s.multiply(), 221)
            self.assertEqual(s.ops, 4*s.frame*(2*W+1))


if __name__ == "__main__":
    unittest.main()
