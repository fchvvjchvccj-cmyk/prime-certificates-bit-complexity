"""同源单字段证书。由二次特征把局部方向与二进商的奇偶性绑定。"""
from math import gcd, isqrt
from collections import Counter
from race_sieve import bounds, jacobi, trace, plan, check


def route(n):
    if n <= 3 or n%4 != 1:
        return
    A = (n-1) & (1-n)
    C, P = (n-1)//A, (n+1)//2
    H = 1+isqrt(C//(A*A))
    if H > n.bit_length():
        return
    lo, hi = bounds(A, C, H)
    if hi-lo+1 > 4*n.bit_length():
        return
    w = 1
    for t in range(1, H):
        w = w*(A*t+2 if t%2 else t) % P
    # D 偶，正向的和严格为正。
    hi = min(hi, (C-1)//A)
    for d in range(lo+lo%2, hi+1, 2):
        w = w*d % P
    J = gcd(P, w)
    if J < P:
        return A, C, P, H, lo, hi, J


def gate(n, d, data):
    A, C, P, H, lo, hi, J = data
    if not 0 < d < n or gcd(1-d, n) != 1 or pow(d, (n-1)//2, n) != n-1:
        return False
    v = 2*(1+d)*pow(1-d, -1, n) % n
    z = trace(v, 2*J, n, Counter())
    return z != 2 and trace(z, P//J, n, Counter()) == 2


def verify(n, cert):
    if type(cert) is not str or len(cert) != n.bit_length() or any(i not in '01' for i in cert):
        return False
    data = route(n)
    return bool(data and gate(n, int(cert, 2), data))


def generate(n, word=None, length=2):
    from secrets import randbits
    data = route(n)
    if not data:
        return
    if word is None:
        word = randbits(n.bit_length())
    if not 0 <= word < 1 << n.bit_length() or not 1 <= length <= n:
        raise ValueError()
    for i in range(length):
        d = (word+i)%n
        if jacobi(d, n) == -1:
            if gate(n, d, data):
                return format(d, f'0{n.bit_length()}b')
            return


def test():
    from flint import fmpz
    counts = Counter()
    for n in range(5, 200001, 4):
        data = route(n)
        if not data:
            continue
        pr = fmpz(n).is_prime()
        old = plan(n, Counter())
        if not pr and n < 5000:
            for d in range(n):
                assert not gate(n, d, data)
                counts['malicious'] += 1
        c = next((z for t in (2,4,6,8) if (z := generate(n, t))), None)
        if not c:
            continue
        assert pr and verify(n, c) and not verify(n, c+'0')
        counts['accepted'] += 1
        A, C, P, H, lo, hi, J = data
        if old:
            assert old[-1] % J == 0
            if old[-1] > J:
                counts['smaller'] += 1
        else:
            counts['unblocked'] += 1
            # 单独对比奇偶绑定。两边都使用正向窄窗口与偶 D。
            u = 1
            for t in range(1,H):
                u = u*t*(A*t+2)%P
            for D in range(lo+lo%2, hi+1, 2):
                u = u*D%P
            if gcd(u,P) == P:
                counts['parity_only'] += 1
                if counts['parity_only'] <= 3:
                    print('strict', n, int(c,2), data)
    print('parity', counts)


if __name__ == '__main__':
    test()
