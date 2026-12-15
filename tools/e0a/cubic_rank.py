"""云端比较。取块与投影不读取余因子分解。三次环专用于 t=0。"""
from math import gcd, isqrt, prod
from itertools import combinations, product
import cubic_gate as cg
from cubic_local import alpha, quotient, Meter
from cubic_parts import blocks, phi, positive
from cubic_band import proof

N0 = 2100014921
F = 1009


class Graph(Meter):
    def __init__(self):
        super().__init__()
        self.linear = self.minor = self.scales = 0

    def joint(self, u, a, b=0):
        if u != cg.X:
            return super().joint(u, a, b)
        assert min(a, b) >= 0
        # 固定的三个乘数分别为 X、2-X²、-1-X。每个低位只需线性组合。
        s = [cg.ONE, cg.X, (2, 0, cg.n-1), (cg.n-1, cg.n-1, 0)]
        d = max(a, b).bit_length()-1
        r = s[(a >> d)+2*(b >> d)]
        for j in reversed(range(d)):
            r = cg.mul(r, r)
            self.squares += 1
            i = ((a >> j) & 1)+2*((b >> j) & 1)
            if i:
                self.linear += 1
                x, y, z = r
                w = [(z, x+3*z, y), (2*x-y, -y-z, -x-z),
                     (-x-z, -y-x-3*z, -z-y)][i-1]
                r = tuple(k % cg.n for k in w)
        assert r == cg.act(u, a, b)
        return r

    def size(self):
        return 6*self.squares+9*self.products+2*self.minor+self.scales

    def counts(self):
        return self.squares, self.products, self.sigma, self.linear, self.size()


def generate(ms, groups):
    g = Graph()
    out = {}
    for row in groups:
        e = alpha(cg.n, prod(row))
        w = g.joint(cg.X, *quotient((cg.n, -1), e, True))
        for m in row:
            out[m] = w if len(row) == 1 else g.joint(w, *quotient(e, alpha(cg.n, m), True))
    assert sorted(out) == sorted(ms)
    return g, out


def check(points, strong=False):
    g = Graph()
    total = 1
    for m, u in points.items():
        a, b = alpha(cg.n, m)
        v = g.joint(u, a, b)
        assert v[1:] == (0, 0)
        chosen = u[1]
        if strong and m == 1519:
            # (43,10) 最高两列为 (1,0),(0,0)，复用首次平方，作用 σ。
            assert (a-b, -b) == (43, 10) and gcd(m, 2*cg.n-1) == 7
            w = g.sig(cg.mul(u, u))
            chosen = (u[0]*w[1]-u[1]*w[0]) % cg.n
            g.minor += 1
        total = total*v[0]*chosen % cg.n
        g.scales += 2
    assert gcd(cg.n, total) == 1
    return g


def forms(n, f, D):
    L = isqrt(D)-1
    U, V = n//(2*D+1), n//L
    rows = [proof(n, f, r, U, V) for r in (n % f, n*n % f)]
    assert all(rows)
    return rows


def small_trials(n):
    # 只依赖公开的 F、n 模 F 和三次方向。逐个检查较小的互补因子。
    assert n % 9 == 2 and n % F == 374 and n % 2
    out = []
    for j, sign in product(range(3), (1, -1)):
        a = n**j % F
        a += F*((sign*2**j-a)*pow(F, -1, 9) % 9)
        if a % 2 == 0:
            a += 9*F
        for x in range(a, isqrt(n)+1, 18*F):
            if x > 1:
                assert n % x
                out.append(x)
    return sorted(out)


def choose(n, mode):
    cg.n, cg.t = n, 0
    assert n > 1 and n % 2 and n % 3 == 2 and cg.prime_small(F)
    N = phi(n)
    assert N % F == 0
    C = N//F
    extra = []
    if mode in 'ABD':
        rows = blocks(n, C, 3, 45045, 4, True)
        small = next(m for j, i, m, _ in rows if (j, i) == (4, 0))
        assert pow(3, 45045*8, small) == small-1 and 49**2 > small
        if mode != 'B':
            big = next(m for j, i, m, _ in rows if (j, i) == (1, 0))
            extra.append(big)
        extra.append(small)
    elif mode == 'C':
        assert C % 7 == 0
        extra.append(7)
    ms = [F]+extra
    m = prod(ms)
    assert N % m == 0 and all(gcd(x, y) == 1 for x, y in combinations(ms, 2))
    if mode == 'D':
        print('D forms', forms(n, F, F*7*49))
    if mode == 'A':
        assert extra[0] == 1519 and positive(n, F*31*49)
    if mode == 'B':
        assert m*m > n and min(n % m, n*n % m)**2 > n
    if mode == 'C':
        a, b = alpha(n, m)
        assert cg.gate(a, -b, m)
    if mode == 'E':
        print('E trials', small_trials(n))
    return ms


def compare():
    for mode in 'DABCE':
        ms = choose(N0, mode)
        paths = [[ms]]
        if len(ms) > 1:
            paths.append([[x] for x in ms])
        if len(ms) == 3:
            paths.extend([[list(pair), [next(x for x in ms if x not in pair)]]
                          for pair in combinations(ms, 2)])
        for groups in paths:
            g, pts = generate(ms, groups)
            v = check(pts, mode == 'A')
            print(mode, groups, g.counts(), v.counts(), 'point bits', 93*len(pts))
            if mode == 'E':
                print('single point', pts)
            # 独立复核只用于实验对照，不参与生成或验证计数。
            for m, u in pts.items():
                assert cg.norm(u) == 1 and cg.power(u, m) == cg.ONE
                if m == 1519:
                    assert cg.power(u, 7) != cg.ONE
        if mode == 'D':
            old = Meter()
            for m, u in generate(ms, [ms])[1].items():
                assert old.det(u) == cg.ONE and old.nontrivial(u)
                assert old.joint(u, *alpha(N0, m)) == cg.ONE
            print('D baseline check', old)


if __name__ == '__main__':
    compare()
