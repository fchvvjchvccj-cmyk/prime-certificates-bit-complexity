"""云端交叉核验全部同阶子式，含符号置换和一次完整七维捕获。"""
from functools import lru_cache
from itertools import combinations
from random import Random
from cubic_lattice import gram, reduce, basis, one, cert_f, proth


def minors(rows):
    g = gram(rows)

    @lru_cache(None)
    def det(I, J):
        if not I:
            return 1
        return sum((-1)**k*g[I[0]][j]*det(I[1:], J[:k]+J[k+1:]) for k, j in enumerate(J))
    d = len(rows)
    return {(i, j): det(i, j) for r in range(d+1)
            for i in combinations(range(d), r) for j in combinations(range(d), r)}


def replace(I, a, b):
    if a not in I or b in I:
        return I, 0
    t = tuple(sorted(b if v == a else v for v in I))
    return t, (-1)**(1+abs(I.index(a)-t.index(b)))


def perm(I, i):
    w = tuple(sorted(i+1 if t == i else i if t == i+1 else t for t in I))
    return w, -1 if i in I and i+1 in I else 1


class Mirror:
    def init(self, b):
        self.d = len(b)
        self.work = minors(b)
        self.old = [r[:] for r in b]
        self.actions = 0
        self.peak = 0

    def shear(self, k, j, q):
        # 整个变换以快照为源。逐位商公式另在商数核验中检查。
        self.actions += 1
        self.old[k] = [x-q*y for x, y in zip(self.old[k], self.old[j])]
        W, T = self.work, {}
        for (I, J), v in W.items():
            ii, r = replace(I, k, j)
            jj, s = replace(J, k, j)
            v += q*(r*W[ii, J]+s*W[I, jj])+q*q*r*s*W[ii, jj]
            T[I, J] = v
            self.peak = max(self.peak, v.bit_length())
        self.work = T

    def swap(self, i):
        self.actions += 1
        self.old[i], self.old[i+1] = self.old[i+1], self.old[i]
        W, T = self.work, {}
        for I, J in W:
            ii, r = perm(I, i)
            jj, s = perm(J, i)
            T[I, J] = r*s*W[ii, jj]
        self.work = T

    def check(self, delta, l):
        for i in range(self.d):
            prefix = tuple(range(i))
            h = prefix+(i,)
            assert self.work[h, h] == delta[i+1]
            for k in range(i+1, self.d):
                assert l[k][i] == self.work[prefix+(k,), h]

    def finish(self):
        assert self.work == minors(self.old)


def digit(a, b, B, C):
    sign = 1 if a >= 0 else -1
    H, R, S = 1, abs(a), b
    while S <= R:
        H, S = 2*H, 2*S
    T = 1
    q = x = y = z = 0
    while T < H:
        e = int(2*R >= S)
        T, R = 2*T, 2*R-e*S
        q, x, y, z = 2*q+e, 2*x+e*B, 2*y+e*C, 4*z+4*e*y+e*C
        assert T*abs(a) == q*S+R and 0 <= R < S
    if 2*R > S:
        q, x, z = q+1, x+B, z+2*y+C
    q, x = sign*q, sign*x
    assert x == q*B and z == q*q*C and abs(2*(a-q*b)) <= b
    if abs(2*(a-q*b)) == b:
        assert abs(q)*b < abs(a)


def main():
    rng = Random(1214)
    for a in range(-128, 129):
        for b in range(1, 33):
            digit(a, b, rng.randrange(-90, 91), rng.randrange(-90, 91))
    m = Mirror()
    for d in range(2, 6):
        for _ in range(10):
            b = [[rng.randrange(-128, 129) if j < i else 1 if j == i else 0
                  for j in range(d)] for i in range(d)]
            m.init(b)
            reduce(b, m)
            m.finish()
    t, f, _ = cert_f()
    n, _ = proth(t, f)
    out = one(n, f, t, 3, 2**150, 2**160, basis(n, f, t, 3), m)
    m.finish()
    print("digits", 257*32, "small", 40, "minors", len(m.work), "operations", m.actions,
          "maxbits", m.peak, "window", out)


if __name__ == "__main__":
    main()
