"""小尺寸精确对照。用两层整数重构同时检验多点求值及转置。"""
from flint import fmpz_mod_poly_ctx
from race_slots import require, unit_grid, grid_size, root_up
from race_jac import primes


def tensor(values, points, rad, length, mod, trans):
    """有限叶按直和公式，渐近版用逐轴求值和转置。"""
    out = [0]*(rad**length if trans else len(points))
    for i, point in enumerate(points):
        for j in range(rad**length):
            t = j
            weight = 1
            for x in point:
                t, e = divmod(t, rad)
                weight = weight*pow(x, e, mod) % mod
            u, v = (j, i) if trans else (i, j)
            out[u] = (out[u]+weight*values[v]) % mod
    return out


def lift(values, points, rad, length, mod, trans, depth):
    if depth == 0:
        return tensor(values, points, rad, length, mod, trans)
    bound = len(values)*(mod-1)**(1+length*(rad-1))
    z = 1
    # 测试规模只取很小的 CRT 模数，乘积不够就报错。
    for p in primes(2000):
        w = lift([v % p for v in values], [[x % p for x in a] for a in points],
                 rad, length, p, trans, depth-1)
        if z == 1:
            out = [0]*len(w)
        inv = pow(z, -1, p)
        out = [v+z*((u-v)*inv % p) for u, v in zip(w, out)]
        z *= p
        if z > bound:
            require(all(x <= bound for x in out))
            return [x % mod for x in out]
    raise AssertionError("测试重构上界不足")


def example(n, r, rad=None):
    d = r-1
    if rad is None:
        rad = 1 << root_up(d.bit_length())
    length, count = 1, rad
    while count < d:
        length += 1
        count *= rad
    size = (d-1)*length*(rad-1)+1
    unit_grid(n, size)
    ctx = fmpz_mod_poly_ctx(n)
    phi = ctx([1]*r)
    g = ctx([1+(j*j*j+7*j) % n for j in range(d)])
    f = ctx([(17*j+9) % n for j in range(d)])
    weights = [(11*j+3) % n for j in range(d)]
    gs = [g.pow_mod(rad**j, phi) for j in range(length)]
    points = [[int(v(i)) for v in gs] for i in range(size)]
    # 用拉格朗日基同时计算回代与转置。只在有限样本显式存储这些列。
    product = ctx([1])
    for i in range(size):
        product *= ctx([-i, 1])
    columns = []
    for i in range(size):
        a, b = divmod(product, ctx([-i, 1]))
        require(not b)
        columns.append((a*pow(int(a(i)), -1, n)) % phi)

    def pair(a):
        return sum(v*int(a[j]) for j, v in enumerate(weights)) % n

    x = [int(f[j]) for j in range(count)]
    y = [pair(a) for a in columns]
    v = lift(x, points, rad, length, n, False, 2)
    w = lift(y, points, rad, length, n, True, 2)
    z = sum((a*i for a, i in zip(columns, v)), ctx([]))
    require(z == f.compose_mod(g, phi))
    require(w[:d] == [pair(g.pow_mod(i, phi)) for i in range(d)])
    require(pair(z) == sum(i*j for i, j in zip(x, w)) % n)
    print("两层重构", n, r, rad, length, size, "标准网格", grid_size(d))


if __name__ == "__main__":
    for n in (101, 101**2, 101*103):
        example(n, 7)
        example(n, 11, 3)
    example(35, 3, 2)
