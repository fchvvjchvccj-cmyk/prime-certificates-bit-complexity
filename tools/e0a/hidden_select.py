"""不读分解的辅助投影。局部最后一层覆盖，固定次修复重数。"""
from math import gcd, prod
from fractions import Fraction
from pathlib import Path
from cubic_recover import factors
from hidden_test import aux, gen, predict


def strip(x):
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v, x


def issue(c, H, a, fused=False):
    h, tail = strip(H)
    assert h > 0 and tail == 1 and c > 1 and gcd(c, 6) == 1 and (c-1) % H == 0
    m, b = 0, 1
    while 3*b <= c-1:
        b *= 3
        m += 1
    e = 4*strip(c-1)[1]
    v = pow(a, e, c)
    y = v
    for _ in range(h-1):
        y = y*y*y % c
    z = A = 1
    third = pow(3, -1, c)
    for j in range(h-1, m):
        w = y*y % c
        g = (2-y-w)*third % c
        if fused:
            # 对应模素数幂的末次覆盖，顺带保留所选层的真实幂。
            g = (g**4*(35+g*(-84+g*(70-20*g)))) % c
            A = (A+g*(y-A)) % c
        z = (z+g*(v-z)) % c
        y = w*y % c
        if j < m-1:
            v = v*v*v % c
    if pow(y-1, 4, c):
        return None
    if not fused:
        A = pow(z, H//3, c)
    t = (A*A*A-1) % c
    if pow(t, 4, c) or gcd(A-1, c) != 1:
        return None
    u = t*pow(H, -1, c) % c
    f = (1-u+(H+1)*u*u*pow(2, -1, c)-(H+1)*(2*H+1)*u**3*pow(6, -1, c)) % c
    return z*f % c


def theory(c, H):
    e = 4*strip(c-1)[1]
    h = strip(H)[0]
    out = Fraction(1)
    for r, j in factors(c).items():
        assert j <= 4
        s, d = strip(r-1)
        if s < h:
            return 0
        out *= Fraction(gcd(d, e), d)*Fraction(3**s-3**(h-1), 3**s)
    return out


def small(c, h):
    ok = total = 0
    for a in range(1, c):
        if gcd(a, c) > 1:
            continue
        total += 1
        z = issue(c, h, a)
        alt = issue(c, h, a, True)
        assert (alt is None) == (z is None)
        if z is not None:
            assert aux(c, h, z) and aux(c, h, alt)
            ok += 1
    assert Fraction(ok, total) == theory(c, h)
    print("C H old new", c, h, predict(c, h), theory(c, h))


if __name__ == "__main__":
    for c, h in [(7, 3), (49, 3), (7**3, 3), (7**4, 3), (91, 3), (19*37*73, 9),
                 (247, 3), (7*19, 3), (7*19**2, 3), (25, 3)]:
        small(c, h)
    n, c, f, h = map(int, Path("checkpoints/hidden-public.txt").read_text().split())
    for a in range(2, 128):
        z = issue(c, h, a)
        if z is not None:
            assert aux(c, h, z)
            assert aux(c, h, issue(c, h, a, True))
            print("public", a, "original", aux(c, h, gen(c, h, a)))
            break
    else:
        raise AssertionError
