"""单迹与辅助证据的独立回归。生成阶段只看公开输入和随机字。"""
from math import gcd, prod
from fractions import Fraction
from pathlib import Path
from cubic_recover import factors
from cubic_gate import prime_small



def D(x, m, n):
    a, b = 2, x % n
    for bit in bin(m)[2:]:
        c = (a*b-x) % n
        a, b = ((a*a-2) % n, c) if bit == '0' else (c, (b*b-2) % n)
    return a


def W(x, k, n):
    a, b = 1, (x-1) % n
    for bit in bin(k)[2:]:
        c = ((a+b)*a-1) % n
        a, b = ((((x+1)*a-b)*a-1) % n, c) if bit == '0' else (c, ((a+b)*b-1) % n)
    return a


def trace(n, f, c, t):
    a = D(t, f//4, n)
    lhs = W((a*a-2) % n, (c-1)//2, n)
    rhs = D(a, c, n)
    assert (a*lhs-rhs) % n == 0
    assert (lhs == 0) == (gcd(n, a) == 1 and rhs == 0)
    return not lhs


def aux(C, H, z):
    a = pow(z, H//3, C)
    return (a*a+a+1) % C == 0


def gen(C, H, a):
    return pow(a, 4*(C-1)//H, C)


def predict(C, H):
    v = Fraction(1)
    for r, k in factors(C).items():
        phi = (r-1)*r**(k-1)
        image = phi//gcd(phi, 4*(C-1)//H)
        v *= Fraction(2*H//3, image) if image % H == 0 else 0
    return v


def boundaries():
    # 人工边界只检验严格不等式与整数舍入，不声称这些模数都有证据。
    for j, cost in enumerate((25**25*2**300 << (56*(769-228)+306*232),
                              (25**25*2**300*(2**768+1)**56 << (156*966))//(2**768+1)**105), 1):
        lo, hi = 0, 2**256
        while hi-lo > 1:
            m = (lo+hi)//2
            if m**600 <= cost:
                lo = m
            else:
                hi = m
        assert lo**600 <= cost < hi**600 and hi == lo+1
        print("boundary", j, "last fail and first pass", lo, hi)


def cases():
    # 盲测参数先按标量逐个验证，再与计数公式对照。
    total = 0
    for n in range(7, 800, 4):
        f = (n+1) & -(n+1)
        c = (n+1)//f
        passed = {t for t in range(n) if trace(n, f, c, t)}
        if prime_small(n):
            assert 4*len(passed) == f*(c-1)
            assert sum((u*u+2) % n in passed for u in range(n)) == 2*len(passed)
            total += 1
        for t in passed:
            for p in factors(n):
                assert any(c % e == 0 and p % (f*e) in (1, f*e-1) and D(t, f*e, p) == 2 % p
                           for e in range(2, c+1))
    print("prime inputs", total)
    for c, h in [(7, 3), (49, 3), (91, 3), (19*37*73, 9), (13*19, 3)]:
        a = [x for x in range(1, c) if gcd(c, x) == 1]
        ok = sum(aux(c, h, gen(c, h, x)) for x in a)
        assert Fraction(ok, len(a)) == predict(c, h)
        print("aux", c, h, ok, len(a), predict(c, h))
    for n in (299, 1331):
        c = (n+1)//4
        t = next(x for x in range(n) if x*x % n == 3)
        assert trace(n, 4, c, t) and 3**10 < c**3
        assert not trace(n, 4, c, 0) and D(0, (n+1)//4, n) == 0
        print("low order", n, c, t)
    # 丢掉模素数幂的检查会放过伪造的辅助证书。
    assert aux(7, 3, 2) and not aux(49, 3, 2)
    for n in range(3, 100, 2):
        for t in range(n):
            a, b = 1, (t-1) % n
            for i in range(16):
                assert W(t, i, n) == a
                a, b = b, (t*b-a) % n
    print("recurrences checked")
    # 选一个实际阶为真约数的正例，完整阶只在统计时测定。
    for c in (400357,):
        f, h = 4, 3
        while f**4 < c:
            f *= 2
        while h**9 < c*c:
            h *= 3
        n = f*c-1
        if (c-1) % h or f.bit_length()%2 or not prime_small(n) or not predict(c, h):
            continue
        fac = tuple(factors(c))
        if len(fac) != 2 or prod(fac) != c or min(fac)**10 <= c**3:
            continue
        a = next((a for a in range(2, 50000) if aux(c, h, gen(c, h, a))), None)
        if a is None:
            continue
        for u in range(1, min(n, 100000)):
            t = (u*u+2) % n
            if not trace(n, f, c, t):
                continue
            for e in fac:
                if D(t, f*e, n) == 2 and (f*e)**2 < n:
                    print("proper", n, f, c, h, a, u, t, e)
                    return
    raise AssertionError("未找到真约数样例")


def large():
    n, C, F, H = map(int, Path("checkpoints/hidden-public.txt").read_text().split())
    # 公共生成和验证不接收 p、q。
    a = next(a for a in range(2, 128) if aux(C, H, gen(C, H, a)))
    z = gen(C, H, a)
    u = next(u for u in range(1, 128) if trace(n, F, C, (u*u+2) % n))
    t = (u*u+2) % n
    assert not aux(C, H, 1) and not trace(n, F, C, 2)
    # 仅做真值复核。对 n 的每个素因子，阶包含两个大素数且二部完整。
    from hidden_seed import sample
    nn, cc, p, q = sample(15208532885)
    assert (n, C) == (nn, cc)
    assert D(t, n+1, n) == 2
    for r in (2, p, q):
        assert gcd(D(t, (n+1)//r, n)-2, n) == 1
    print("blind success", a, u, t, "exact order by independent oracle", (n+1).bit_length())
    m = 4*(C-1)//H
    print("cost", F.bit_length()-1, C.bit_length(), H.bit_length(), m.bit_length(), m.bit_count(),
          m.bit_length()+m.bit_count()-2, 2*107+1, F.bit_length()-3+2*C.bit_length()-2)
    assert C**2 <= H**9 and C <= F**4 and F**5 < 16*n+16
    print("boundary", C.bit_length(), (C**3).bit_length(), H**9//C**2, F**4//C)
    print("word lower", float(Fraction(F*(C-1), 2**(n.bit_length()+1))*Fraction(4*(p-1)*(q-1),9*2**C.bit_length())))


if __name__ == "__main__":
    boundaries()
    cases()
    large()
