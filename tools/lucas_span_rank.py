"""用整除和行列式核对大批根的消去重数。只测试范数等式，不以有限点代替域论证明。"""
from lucas_ray_math import dickson


def determinant(a):
    # Bareiss 整除消元。前主元为零时交换行。
    last = sign = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            k = next(k for k in range(i+1, len(a)) if a[k][i])
            a[i], a[k] = a[k], a[i]
            sign *= -1
        p = a[i][i]
        for l in range(i+1, len(a)):
            for r in range(i+1, len(a)):
                z, rem = divmod(a[l][r]*p-a[l][i]*a[i][r], last)
                assert rem == 0
                a[l][r] = z
        last = p
    return sign*a[-1][-1]


def norm(modulus, coeff):
    # 首一关系按升幂排列。依次乘 X，形成相对于幂基的矩阵各列。
    m = len(modulus)-1
    assert modulus[m] == 1 and len(coeff) <= m
    v = coeff+[0]*(m-len(coeff))
    columns = []
    for _ in range(m):
        columns.append(v)
        v = [y-v[-1]*x for x, y in zip(modulus, [0]+v[:-1])]
    return determinant(columns)


def polynomial(k):
    a, b = [2], [0, 1]
    for _ in range(1, k):
        a, b = b, [x-y for x, y in zip([0]+b, a+[0, 0])]
    return b


def strip(v):
    v = abs(v)
    assert v
    for p in (2, 3):
        while not v % p:
            v //= p
    return v


def run():
    h = 6**8
    n = h**4+h*h-1
    r = h//6
    x = dickson(-pow(13, -1, n), h**3+h, n)
    assert dickson(x, r, n) == 1
    for m in (2, 3):
        y = dickson(x, r//m, n)
        f = polynomial(m)
        f[0] -= 1
        z = sum(c*y**i for i, c in enumerate(f))
        assert z and z % n == 0
        for s in (1, 2, 3, 6, 12):
            g = polynomial(m*s)
            g[0] -= 1
            p = polynomial(s)
            p[0] -= y
            assert abs(norm(g, p)) == abs(z)**s
        for d in (1, 2, 4, 8):
            # 令 T=6^(8/d)*ξ，T^(4d)+T^(2d)−1=0，T 映为 6^(8/d)。
            t = 6**(8//d)
            big, low = divmod(y, t)
            g = [-1]+[0]*(2*d-1)+[1]+[0]*(2*d-1)+[1]
            coeff = [0]*(m+1)
            q = [1]
            for i, c in enumerate(f):
                for k, u in enumerate(q):
                    coeff[k] += c*u
                q = [low*a+big*b for a, b in zip(q+[0], [0]+q)]
            a = strip(norm(g, coeff))
            assert a % n == 0
            print("末次、次数、提升范数位长、大块秩", m, d, a.bit_length(), r//m)


if __name__ == "__main__":
    run()
