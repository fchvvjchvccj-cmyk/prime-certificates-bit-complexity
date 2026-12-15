"""三次短商证书。候选向量在云端以有理数格基规约寻找，复核全用整数。"""
from fractions import Fraction
from math import gcd, isqrt, prod
from cubic_parts import phi, blocks, certify, positive
from cubic_gate import prime_small


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def reduce_basis(rows):
    def gram():
        w, mu = [], []
        for row in rows:
            z = list(map(Fraction, row))
            u = []
            for t in w:
                k = dot(z, t)/dot(t, t)
                z = [a-k*b for a, b in zip(z, t)]
                u.append(k)
            w.append(z)
            mu.append(u)
        return w, mu

    i = 1
    w, mu = gram()
    while i < len(rows):
        for j in reversed(range(i)):
            k = round(mu[i][j])
            if k:
                rows[i] = [x-k*y for x, y in zip(rows[i], rows[j])]
                w, mu = gram()
        if dot(w[i], w[i]) >= (Fraction(3, 4)-mu[i][i-1]**2)*dot(w[i-1], w[i-1]):
            i += 1
        else:
            rows[i], rows[i-1] = rows[i-1], rows[i]
            w, mu = gram()
            i = max(1, i-1)
    return rows


def basis(n, f, r):
    for j in range(4):
        d = int(j == 3)
        c = f*(j == 2)-3*d*r
        b = f*f*(j == 1)-2*c*r-3*d*r*r
        a = (-(b*r+c*r*r+d*r**3)*pow(n, -1, f**3)) % (f**3)+f**3*(j == 0)
        yield [a, b, c, d]


def proof(n, f, r, U, V):
    weights = [V, 1, U, U*U]
    rows = [[v*w for v, w in zip(row, weights)] for row in basis(n, f, r)]
    for row in reduce_basis(rows):
        if sum(map(abs, row)) >= f**3:
            continue
        a, b, c, d = [v//w for v, w in zip(row, weights)]
        assert (a*n+b*r+c*r*r+d*r**3) % (f**3) == 0
        assert (b+2*c*r+3*d*r*r) % (f*f) == 0 and (c+3*d*r) % f == 0
        assert abs(a)*V+abs(b)+abs(c)*U+abs(d)*U**2 < f**3
        for m in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if all((a*n+b*x+c*x*x+d*x**3) % m for x in range(m)):
                return a, b, c, d, m


def try_band(n, f, D):
    U = n//(2*D+1)
    L = isqrt(D)-1
    assert L > 0 and phi(L-1) < D and gcd(n, f) == 1
    V = n//L
    certs = [proof(n, f, r, U, V) for r in (n % f, n*n % f)]
    if all(certs):
        print("limits", L, U, V, "forms and root tests", certs)
        return True


def find():
    # n 只按 F 选择剩余类。寻块未预置 N 余因子的素因子。
    for f in (1009, 3001, 10009, 30013, 100003):
        assert prime_small(f)
        r = next(x for x in range(f) if phi(x) % f == 0)
        for u in range(1, 80000):
            n = f*(2*f*f+u)+r
            if n % 6 != 5 or pow(2, n-1, n) != 1:
                continue
            C = phi(n)//f
            rows = blocks(n, C, 3, 45045, 14, True)
            D = f*prod(t[3] for t in rows)
            if D <= f or positive(n, D) or n//(2*D+1) < 3*f or D < f*f//100:
                continue
            for t in range(15):
                res = certify(n, f, rows, t)
                if res and res[0] == D:
                    if try_band(n, f, D) and any(not prime_small(v[2]) for v in res[2]):
                        print("joint sample", n, f, D, t, res)
                        return
                    break
    print("no example")


if __name__ == "__main__":
    find()
