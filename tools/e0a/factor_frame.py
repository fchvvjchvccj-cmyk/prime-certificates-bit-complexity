"""独立的逐列回归和计时检查。只在云端运行。Python 算术只作对照，不当机器费用。"""

from math import gcd, isqrt


def budgets(b):
    u = v = 0
    while b > 64:
        r = b // 2 + 2
        u += b*r
        v += b*(r-1)
        b = r
    return u, v


def schedule(b, K):
    w = 1+3*b//8
    N = (b+K+1)//K
    C = (20*K+8)*N+4
    P = ((N+1)//2)*((12*K+8)*N+4)
    total = (5*(N+1)+1)*C
    feed = w+5+((w+4)//K+1)*C
    turn = 2*(5*K+2)*N+2
    prefix = 2*b+3*w+6+6*b+3+5*b+8+N*(5*K+2)+feed+turn+total
    return N, w, C, P, prefix


def span(K, q):
    exp, powq = 0, 1
    while powq*q < 1 << K:
        powq *= q
        exp += 1
    assert exp and powq == q**exp and powq < 1 << K <= powq*q
    return exp


def words(n, X, K):
    N = schedule(n.bit_length(), K)[0]
    return [(0, 0, (n >> (K*i)) % (1 << K), (X >> (K*i)) % (1 << K),
             (X >> (K*i)) % (1 << K)) for i in range(N)]


def value(rows, j, K):
    return sum(row[j] << (K*i) for i, row in enumerate(rows))


def cycle(rows, K, first, last, gain, den):
    # 前程从最低位起处理，对首块单独减一，低位必为一。
    carry = int(first)
    for i, (x, y, n, t, X) in enumerate(rows):
        source = n-int(i == 0) if first else x if last else y
        carry, prod = divmod((0 if first else gain*t)+carry, 1 << K)
        rows[i] = source, 0, n, prod, X
    assert carry == 0
    # 回程从最高位起长除，返回未提交试商及余数。
    rem = 0
    for i in reversed(range(len(rows))):
        x, _, n, t, X = rows[i]
        y, rem = divmod((rem << K)+x, den)
        assert 0 <= y < 1 << K
        rows[i] = x, y, n, t, X
    return rem


def extract(n, X, K, q, square=True):
    # 这里在逐列循环结束后才与直接分解结果比较。
    h = 2 if square else 1
    j = span(K, q**h)
    D = q**(h*j)
    rows = words(n, X, K)
    assert n % 2 and n > 1 and X < n
    r = cycle(rows, K, True, False, 0, D)
    i = 0
    while r == 0:
        i += 1
        r = cycle(rows, K, False, False, q**j, D)
    g = gcd(D, r)
    tail = 0
    while g > 1:
        g, d = divmod(g, q)
        assert d == 0
        tail += 1
    m = q**(tail//h)
    assert cycle(rows, K, False, True, m, m**h) == 0
    z, v, saved, T, copy = [value(rows, l, K) for l in range(5)]
    assert (saved, copy) == (n, X)
    k, pure = 0, n-1
    while pure % D == 0:
        k, pure = k+h*j, pure//D
    while pure % q == 0:
        k, pure = k+1, pure//q
    assert i == k//(h*j) and z == pure*q**(k % (h*j))
    assert v == pure*q**(k % h) and T == q**(k//h) and v*T**h == n-1
    ok = False
    if square:
        for _, a, _, b, _ in rows:
            if a != b:
                ok = a < b
        assert ok == (v < T)
        if not ok:
            for l in reversed(range(len(rows))):
                _, _, a, _, b = rows[l]
                rows[l] = 0, 0, a, b, b
            assert rows == words(n, X, K)
    return ok, v, T, k, j, i+2+int(square)


def is_prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def regression():
    tried = ok = 0
    paths = {}
    examples = {}
    for K in (6, 7, 8, 10):
        for q in (2, 3, 5, 7, 11):
            if q*q >= 1 << K:
                continue
            for n in range(3, 4096, 2):
                tried += 1
                X = (n//3+1) % n
                extract(n, X, K, q, False)
                hit, v, T, _, _, _ = extract(n, X, K, q)
                if not hit:
                    continue
                ok += 1
                assert n < T**3 and (v*T).bit_length() <= (2*n.bit_length()+2)//3
                prime = is_prime(n)
                for a in range(1, min(n, 35)):
                    y = pow(a, v*T, n)
                    accept = y != 1 and pow(y, T, n) == 1
                    assert accept == (prime and y != 1)
                b = n.bit_length()
                N, w, C, P, H = schedule(b, K)
                if K != 8 or 1 << (w+4) >= n:
                    continue
                for i in range(1 << w):
                    X = 8*((1 << w)+i)+3
                    a = X*pow(1 << (N*K), -1, n) % n
                    y = pow(a, v*T, n)
                    z = pow(y, T, n)
                    stop = "前筛" if pow(a, 12, n)*X % n == X else "投影" if y == 1 else "回验"
                    key = prime, stop
                    paths[key] = paths.get(key, 0)+1
                    if prime and stop == "回验":
                        assert z == 1
                    elif not prime and stop == "回验":
                        assert z != 1
                    examples[key] = n, q, T, v, i, a, y, z
    print("小规模成对程序数、门命中数", tried, ok)
    print("逐字路径", paths)
    print("末例 n q T v i a y z", examples)
    assert len(paths) == 6


def sample():
    # E3 在 R0036 提供的同一输入，改测平方部分。因子仅用于离线核验。
    n, q, K, p = 2*3**82870+1, 3, 16384, 13043
    assert is_prime(p) and n % p == 0
    b = n.bit_length()
    N, w, C, P, H = schedule(b, K)
    u, limit = budgets(b)
    X = (8 << w)+3
    hit, v, T, k, j, count = extract(n, X, K, q)
    _, unit, _, _, full, turns = extract(n, X, K, q, False)
    assert hit and v == unit == 2 and k == 82870
    assert 512*(C*count+8) <= b*b
    assert 512*(C*(turns+1)+8) <= b*b
    print("云端样例 b w N C P H U V", b, w, N, C, P, H, u, limit)
    print("完整幂块、往返、成本，成对幂块、往返、成本", full, turns, C*turns, j, count, C*count)
    print("恢复帧剩余，比较后剩余", limit+w-H-1, limit+w-H-1-C*count)
    for E, bound in ((T*v, 23), (T, 15)):
        j = E.bit_length()-1
        assert j*P >= bound*b*b
        print("指数位长、二进制平方数、附加乘数、仅平方价", j+1, j, E.bit_count()-1, j*P)
    ys = []
    for i in range(8):
        a = (X+8*i)*pow(1 << (N*K), -1, p) % p
        assert gcd(X+8*i, n) == 1 and pow(a, 12, p) != 1
        y = pow(a, T*v, p)
        z = pow(y, T, p)
        assert z == pow(a, n-1, p) and z != 1 and y != 1
        ys.append((a, y, z))
    print("八类 a y z 模 13043", ys)
    for b in (131072, 262144, 1048576):
        N, w, C, P, H = schedule(b, K)
        print("阈值 b N H C P 余下可付双轮平方数", b, N, H, C, P, (budgets(b)[1]+w-H-1)//P)


if __name__ == "__main__":
    assert budgets(2048) == (2808074, 2804028)
    regression()
    sample()
