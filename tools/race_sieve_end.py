"""有符号三次终检。复用 RaceBridgeBand 与 RaceBridgeSigned 的窗口和恢复条件。"""
from math import isqrt
from race_sieve import trace, Counter


def near(A, R, D):
    # 保存带符号的贝祖系数。下一分母越界时取本项。
    a, r, b, q = A, R, 0, 1
    while r and abs(b-(a//r)*q) <= 2*D:
        k, rem = divmod(a, r)
        a, r, b, q = r, rem, q, b-k*q
    e = r if q > 0 else -r
    Q = abs(q)
    U = (Q*R-e)//A
    assert 1 <= Q <= 2*D and Q*R == A*U+e and (2*D+1)*abs(e) <= A
    return Q, U, e


def ceiling_cube(a):
    l, r = 0, 1 << ((a.bit_length()+2)//3)
    while l+1 < r:
        m = (l+r)//2
        if m**3 >= a:
            r = m
        else:
            l = m
    return r


def roots(q, e, c, m, radius, cost):
    # 一阶差分是凸二次式，按其负区间切成至多三条单调链。
    def val(z):
        cost["cubic"] += 1
        return ((q*z+e)*z+c)*z+m

    def diff(z):
        cost["diff"] += 1
        return (3*q*z+3*q+2*e)*z+q+e+c

    def first(lo, hi, yes):
        while lo < hi:
            z = (lo+hi)//2
            if yes(z):
                hi = z
            else:
                lo = z+1
        return lo

    l, r = -radius, radius
    if l == r:
        return {l} if val(l) == 0 else set()
    t = max(l, min(r-1, (-(3*q+2*e)+3*q)//(6*q)))
    a = first(l, t, lambda z: diff(z) < 0)
    b = first(t, r, lambda z: diff(z) >= 0)
    found = set()
    for lo, hi, sign in ((l, a, 1), (a, b, -1), (b, r, 1)):
        z = first(lo, hi, lambda z: sign*val(z) >= 0)
        # 单调段的零值可以连续，非零三次式至多有三个不同根。
        for i in range(z, min(z+3, hi+1)):
            if val(i) != 0:
                break
            found.add(i)
    return found


def hit(n, A, cost):
    if n <= 3 or A < 262144 or (n+1) % A:
        raise ValueError()
    T, R = divmod((n+1)//A, A)
    if T**3 > A**4:
        raise ValueError()
    D = ceiling_cube(A)
    Q, U, e = near(A, R, D)
    for k in range(-2, 2):
        t = R+A*k
        delta = t*t+4*(T-k)
        if delta < 0:
            continue
        cost["sqrt"] += 1
        s = isqrt(delta)
        if s*s == delta and s > abs(t) and (s-t) % 2 == 0:
            return 1+A*((s-t)//2)
    pad = 32*D*(D+1)
    lo = -((4*Q*D*D+4*A+pad-16*Q*T)//(16*A))
    hi = (16*Q*T+(4*A if Q*D*D <= A else A)+pad)//(16*A)
    assert hi <= lo
    if hi == lo:
        m = lo
        for z in roots(Q, e, A*m-Q*T-U, m, D//2, cost):
            if not z or m % z or (m//z-U) % Q:
                continue
            k = (m//z-U)//Q
            y = z+R+A*k
            if (k >= 2 or k <= -3) and z*y > 0:
                i = z if z > 0 else -y
                assert 1 < 1+A*i < n and n % (1+A*i) == 0
                return 1+A*i


def signed(n, A, h, tags, cost=None):
    # 此入口用试除检查标签。长标签需要换成独立的素性子证书。
    if cost is None:
        cost = Counter()
    if n <= 3 or not n % 2 or A < 262144 or (n+1) % A or not 0 <= h < n:
        return False
    if ((n+1)//(A*A))**3 > A**4 or len(tags) > A.bit_length():
        return False
    rem, w = A, 1
    for p in tags:
        if not 2 <= p <= rem or rem % p or any(p % j == 0 for j in range(2, isqrt(p)+1)):
            return False
        while rem % p == 0:
            rem //= p
        w = w*(trace(h, A//p, n, cost)-2) % n
    return rem == 1 and w != 0 and trace(h, A, n, cost) == 2 and hit(n, A, cost) is None
