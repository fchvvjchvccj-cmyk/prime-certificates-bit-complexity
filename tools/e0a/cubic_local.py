"""三次环分块投影与短指数核验。独立统计环乘法和控制参数。"""
from math import gcd, prod, isqrt
import cubic_gate as cg
from cubic_parts import blocks, phi, positive
from cubic_band import try_band


def norm(x):
    a, b = x
    return a*a-a*b+b*b


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def quotient(x, y, exact=False):
    h = norm(y)
    a, b = y
    u, v = times(x, (a-b, -b))
    if exact:
        assert u % h == v % h == 0
    return (2*u+h)//(2*h), (2*v+h)//(2*h)


def alpha(n, m):
    x, y = (m, 0), (n, -1)
    while norm(y):
        t = times(quotient(x, y), y)
        x, y = y, (x[0]-t[0], x[1]-t[1])
        assert norm(y) < norm(x)
    for _ in range(6):
        a, b = x
        if a > 0 > b:
            assert norm(x) == m and (a+n*b) % m == 0 and gcd(b, m) == 1
            return x
        x = times(x, (1, 1))
    raise AssertionError


class Meter:
    # 共轭映射按线性操作另记。乘法包括普通环平方，不含标量层。
    def __init__(self):
        self.s = (cg.t+2, cg.t, -1)
        self.s2 = cg.mul(self.s, self.s)
        self.squares = self.products = self.sigma = 0

    def sig(self, x):
        self.sigma += 1
        a, b, c = x
        return tuple((i+b*j+c*k) % cg.n for i, j, k in
                     zip((a, 0, 0), self.s, self.s2))

    def mul(self, x, y):
        self.products += 1
        return cg.mul(x, y)

    def joint(self, u, a, b=0):
        # 以三个共轭中指数最小者为零点，仅保留两个非负指数。
        exps = (a, b, 0)
        k = min(exps)
        xs = [u]
        if b != k or k:
            xs.append(self.sig(u))
        if k:
            xs.append(self.sig(xs[-1]))
        terms = [(x, e-k) for x, e in zip(xs, exps) if e > k]
        if not terms:
            return cg.ONE
        both = None
        out = None
        for j in reversed(range(max(e.bit_length() for _, e in terms))):
            if out is not None:
                out = cg.mul(out, out)
                self.squares += 1
            selected = [x for x, e in terms if e >> j & 1]
            if len(selected) == 2:
                if both is None:
                    both = self.mul(*selected)
                selected = [both]
            if selected:
                out = selected[0] if out is None else self.mul(out, selected[0])
        return out

    def det(self, u):
        v = self.sig(u)
        return self.mul(self.mul(u, v), self.sig(v))

    def nontrivial(self, u):
        x, y, z = u
        d, h, k = self.det((x-1, y, z))
        return h == k == 0 and gcd(d, cg.n) == 1

    def __repr__(self):
        return str((self.squares, self.products, self.sigma))


def demo(n, F, t, a, E, J):
    N = phi(n)
    C = N//F
    assert n % 3 == 2 and N % F == 0 and (F == 1 or cg.prime_small(F))
    assert isqrt(n)**2 != n and n % 2
    rows = blocks(n, C, a, E, J, True)
    M = ([F] if F > 1 else [])+[r[2] for r in rows]
    assert N % prod(M) == 0
    assert all(gcd(x, y) == 1 for j, x in enumerate(M) for y in M[:j])
    D = F*prod(r[3] for r in rows)
    cg.n, cg.t = n, t
    assert gcd(n, t*t+3*t+9) == 1
    # 先投影，生成过程无需预先验证 X 的长幂。
    make, local, raw, compact = Meter(), Meter(), Meter(), Meter()
    T = alpha(n, prod(M))
    w = make.joint(cg.X, *quotient((n, -1), T, True))
    leaves = [make.joint(w, *quotient(T, alpha(n, m), True)) for m in M]
    # 独立验证各叶。只使用叶上的短等式和非平凡性。
    for m, u in zip(M, leaves):
        assert local.det(u) == cg.ONE and local.nontrivial(u)
        assert local.joint(u, *alpha(n, m)) == cg.ONE
    # 比较基线与单点短坐标。
    assert raw.det(cg.X) == cg.ONE
    assert raw.joint(cg.X, n) == raw.sig(cg.X)
    assert compact.det(w) == cg.ONE and compact.joint(w, *T) == cg.ONE
    for m in M:
        assert raw.nontrivial(raw.joint(cg.X, N//m))
        assert compact.nontrivial(compact.joint(w, *quotient(T, alpha(n, m), True)))
    assert positive(n, D) or try_band(n, F, D)
    print("split squares,products,gcd", E.bit_length()-1+J-1, E.bit_count()-1, 3*J)
    print("input,masses,D", n, M, D, "raw,make,leaf,compact", raw, make, local, compact)


if __name__ == "__main__":
    demo(137, 1, 0, 3, 45045, 2)
    demo(1031, 1, 2, 3, 1, 4)
    demo(2100014921, 1009, 0, 3, 45045, 4)
