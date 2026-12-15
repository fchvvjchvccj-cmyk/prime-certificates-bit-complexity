"""端点判据和两类早退的独立回归。大输入只以小因子证明不等，不将 Python 运算视作双栈时钟。"""

from collections import Counter
from math import gcd, isqrt

from factor_frame import extract, is_prime, schedule
from short_tree import clocks, fee, pack, width

K = 16384


def sixth(z, n):
    return z in (1, n - 1) or (z*z + 1 - z) % n == 0 or (z*z + 1 + z) % n == 0


def old(n, a, v, T):
    x = pow(a, v*T, n)
    return x != 1 and pow(x, T, n) == 1


def route(n, a, v, T):
    y = pow(a, (v//2)*T, n)
    if y in (1, n - 1):
        return "回退"
    return "接受" if sixth(pow(y, T//3, n), n) else "拒绝"


def tiny():
    hits = Counter()
    linear = 0
    for k in range(1, 6):
        T = 3**k
        for v in range(2, T, 2):
            n = 1 + v*T*T
            prime = is_prime(n)
            fixed = route(n, 2, v, T)
            assert (fixed == "接受") == old(n, 2, v, T)
            assert fixed != "拒绝" or not prime
            for a in range(min(n, 101)):
                good = old(n, a, v, T)
                assert good == (route(n, a, v, T) == "接受")
                with_two = good if fixed == "回退" else fixed == "接受"
                assert with_two == (good or old(n, 2, v, T))
                assert not with_two or prime
                hits[fixed] += 1
                u = isqrt(v//3)
                if v == 3*u*u:
                    D = 3*T*u
                    assert (D**2 + 3) % n == 0
                    y = pow(a, (v//2)*T, n)
                    z = pow(y, T//3, n)
                    sign = z in (1, n - 1)
                    lines = any((2*z + t + j*D) % n == 0 for t in (-1, 1) for j in (-1, 1))
                    assert good == (y not in (1, n - 1) and (sign or lines))
                    linear += 1
    assert len(hits) == 3 and linear > 0
    print("小输入逐字对照、底数二出口和线性末验", sum(hits.values()), dict(hits), linear)


def binary(d):
    # 交付端点及额外乘法都切断当前平方段。每段均从独立预置的控制带进入。
    assert d > 0
    lens = []
    pending = 0
    for bit in bin(d)[3:]:
        pending += 1
        if bit == "1":
            lens.append(pending)
            pending = 0
    if pending:
        lens.append(pending)
    assert sum(lens) == d.bit_length() - 1
    return lens


def sweeps(N, H, L):
    W = 3*K + 2
    return 2*H*W + ((L*N + 1)//2)*(4*W*(N - H) + 4) + L


def compare(N, *ds):
    lens = [L for d in ds for L in binary(d)]
    sq = sum(lens)
    mult = sum(d.bit_count() - 1 for d in ds)
    # 每段的装带与每次读带分开收，普通乘法、装帧、算术比较和保存底数另算。
    return sq, mult, len(lens), sum(sweeps(N, 4, L) for L in lens) + sq


def gap(n):
    assert n > 1 and n % 2
    parts = [len(t) for t in bin(n)[2:].split("1")[1:-1]]
    j = 1
    while len({t % 256 for t in parts}) == 1 and max(parts) >= 256:
        parts = [t//256 for t in parts]
        j += 1
    raw = [len(t) for t in bin(n)[2:].split("1")[1:-1]]
    hit = len(set(raw)) == 1 and 0 < raw[0] < len(raw)
    b = n.bit_length()
    assert 1 <= j <= (b.bit_length() + 7)//8
    return hit, j, 8*(b - 1) + 5 + j*(12*(b - 1) + 4)


def fixed(n):
    return [h for h in range(2, 362) if (((1 << h) - 1)*n + 1).bit_count() == 1]


def late():
    p = 13043
    n = 2*3**82870 + 1
    assert n % p == 0 and is_prime(p)
    b = n.bit_length()
    N, _, C, _, _ = schedule(b, K)
    w = width(3, b)
    P = fee(3, b) + pack(K, b, w)
    assert (b, N, w, P) == (131347, 9, 1027, 158337215)
    R = 1 << (N*K)
    hit, j, scan = gap(n)
    assert not hit and not fixed(n)
    A = [2]
    for r in range(8):
        X = 8*((1 << w) + r) + 3
        a = X*pow(R, -1, p) % p
        assert gcd(X, n) == 1 and pow(a, 12, p) != 1
        ok, v, T, k, block, turns = extract(n, X, K, 3)
        assert ok and v == 2 and T == 3**41435 and k == 82870
        A.append(a)
    e = (v//2)*T
    J = C*turns
    U, V = clocks(b)
    print("迟拒 b w N C P 块长 往返 J U V", b, w, N, C, P, block, turns, J, U, V)
    print("间距轮数与费用、严格 V 下可用后继步数（仅固定筛、附加间距筛）", j, scan,
          V - P - J - 2, V - P - J - scan - 2)
    data = []
    for a in A:
        y = pow(a, e, p)
        z = pow(y, T//3, p)
        terminal = pow(z, 6, p)
        assert terminal == pow(a, n - 1, p) != 1
        assert y not in (1, p - 1) and not sixth(z, p)
        data.append((a, y, z, terminal))
    print("底数二和八类短字模 13043 的 a,y,z,总幂", data)
    for key, ds in (("原", (v*T, T)), ("首投影", (e,)), ("回验", (T//3,)), ("六次根", (e, T//3, 2))):
        result = compare(N, *ds)
        assert result[-1] > V
        print(key, "平方、另乘、连续段、四列平方含装带", *result)


def shape(h, r):
    n = ((1 << (h*r)) - 1)//((1 << h) - 1)
    b = n.bit_length()
    N, _, C, _, _ = schedule(b, K)
    w = width(3, b)
    P = fee(3, b) + pack(K, b, w)
    hit, j, scan = gap(n)
    assert hit and n % ((1 << r) - 1) == 0
    assert fixed(n) == ([h] if h <= 361 else [])
    if h == 367:
        odd_part = (n - 1)//((n - 1) & (1 - n))
        assert odd_part % (h*r) == 0 and pow(2, h*r, n) == 1
    scale = pow(2, 12*N*K, n)
    units = 0
    for tag in range(8):
        X = 8*((1 << w) + tag) + 3
        assert pow(X, 13, n) != X*scale % n
        units += int(gcd(X, n) == 1)
        ok, v, T, k, _, turns = extract(n, X, K, 3)
        assert not ok and v >= T
    new = fee(3, b) + 6*b + 3 + scan + 1
    assert new < clocks(b)[1]
    print("等距 h r b w 单位字数 三赋值 往返数", h, r, b, w, units, k, turns)
    print("仅固定筛时，命中即停或进入备用前含尾检", P - (5*N + 5)*C + 1 if h <= 361 else P + C*turns + 1)
    print("变长筛 j 扫描费 直读核验 已抽样核验", j, scan, 2*b + scan + 3, new)


def window():
    for H in (3, 4):
        for extra in (0, 5767141):
            def charge(L):
                return 158331456 + extra + 2064460 + L + sweeps(9, H, L) + 1
            L = 1
            while charge(L + 1) < clocks(131072)[1]:
                L += 1
            assert L == (2127 if H == 3 else 2552) - int(extra > 0)
            print("直转 H 扫描费 单段上限 末个可行价 首个超限价", H, extra, L, charge(L), charge(L + 1))


if __name__ == "__main__":
    tiny()
    window()
    late()
    shape(3, 43717)
    shape(367, 733)
