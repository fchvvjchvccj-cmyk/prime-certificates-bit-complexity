"""从模数独立选取小因子，先核验返回，再交付长链。造数和慢速对照单列。"""
from math import gcd, isqrt, lcm, prod
from lucas_ray_math import dickson, skip


def small(n, sign=1, limit=8):
    # 除掉更小的所有素因子，因此新命中的 i 必为素数。
    b = n.bit_length()
    x = n+sign
    chosen = []
    for i in range(2, b+1):
        if x % i:
            continue
        if i*i > b:
            chosen.append(i)
            if len(chosen) == limit:
                break
        while x % i == 0:
            x //= i
    return chosen


def jump(n, x, d, m):
    # 不信任 m，不对 n 作素性假设。None 表示调用者须使用普通算法。
    if m <= 0 or dickson(x, m, n) != 2 % n:
        return None
    if dickson(x, m+1, n) == x:
        return dickson(x, pow(36, d, m), n)
    return skip(x, m, 36**d, n)


def auto(n, x, d):
    return jump(n, x, d, prod(small(n)))


def example():
    # 固定一族测试参数，额外的乘数只改变造数，不向自动程序传入任何因子。
    factors = [41, 43, 47, 53, 59, 61, 67, 71]
    k = 410
    for h in range(1, 14000):
        if any(h % i == 0 for i in (37, 41, 43, 47, 53, 59, 61, 67, 71)):
            continue
        n = 6*h*prod(factors)*5**k-1
        if pow(2, n-1, n) != 1:
            continue
        assert n < (5**k-1)**2 and n % 2 == 1
        for t in range(3, 200):
            r = dickson(t, 6*h*prod(factors), n)
            if dickson(r, 5**k, n) != 2 or gcd(dickson(r, 5**(k-1), n)-2, n) != 1:
                continue
            x = dickson(t, 6*h*5**k, n)
            if any(dickson(x, prod(factors)//u, n) == 2 for u in factors):
                continue
            assert dickson(x, prod(factors), n) == 2
            assert small(n) == factors
            return n, x, h, t, factors
    raise AssertionError("未找到输入")


def order(i):
    return next(k for k in range(1, i) if pow(36, k, i) == 1)


def run():
    assert jump(125, 7, 1, 5) == dickson(7, 36, 125)
    assert jump(125, 7, 1, 0) is None
    n, x, h, t, factors = example()
    b = n.bit_length()
    per = lcm(*(order(q) for q in factors))
    assert per > 2*b and auto(n, t, b) is None
    s = isqrt(b)
    u = v = x
    seen = {u}
    pieces = 0
    for j in range(0, b, s):
        step = min(s, b-j)
        v = auto(n, v, step)
        for _ in range(step):
            u = dickson(u, 36, n)
            assert u not in seen
            seen.add(u)
        assert u == v
        pieces += 1
    assert v == auto(n, x, b)
    print("位长、造数乘子、造数起点、小因子、阶、三十六的阶、分段数、异值数",
          b, h, t, factors, prod(factors), per, pieces, len(seen), flush=True)
    total = 0
    for n in range(2, 128):
        for x in range(n):
            for d in (0, 1, n.bit_length()):
                y = auto(n, x, d)
                if y is not None:
                    assert y == dickson(x, 36**d, n)
                    total += 1
    print("小模数命中核对", total, flush=True)


if __name__ == "__main__":
    run()
