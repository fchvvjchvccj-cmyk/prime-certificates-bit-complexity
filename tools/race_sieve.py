"""第三十二轮。只用公开输入构造异侧覆盖。外验不相信种子与投影来源。"""
from collections import Counter
from math import gcd, isqrt, lcm
from secrets import randbits


def bounds(A, C, H):
    return max(H*H, -((H*H-H*C)//(A*H+1))), (H*C+H*H)//(A*H-1)


def jacobi(a, n):
    s = 1
    a %= n
    while a:
        while not a & 1:
            a >>= 1
            if n % 8 in (3, 5):
                s = -s
        if a % 4 == n % 4 == 3:
            s = -s
        a, n = n % a, a
    return s if n == 1 else 0


def trace(x, e, n, cost):
    # 每层从相邻两迹同时得到双倍及和。末层只算需要的一个。
    if e == 0:
        return 2
    if e == 1:
        return x
    a, b = x, (x*x-2) % n
    cost["trace_sq"] += 1
    bits = bin(e)[3:]
    for bit in bits[:-1]:
        mid = (a*b-x) % n
        if bit == '0':
            a, b = (a*a-2) % n, mid
        else:
            a, b = mid, (b*b-2) % n
        cost["trace_sq"] += 1
        cost["trace_mul"] += 1
    if bits[-1] == '1':
        cost["trace_mul"] += 1
        return (a*b-x) % n
    cost["trace_sq"] += 1
    return (a*a-2) % n


def plan(n, cost):
    if n <= 3 or n % 4 != 1:
        return
    b = n.bit_length()
    A = (n-1) & (1-n)
    C, P = (n-1)//A, (n+1)//2
    H = 1+isqrt(C//(A*A))
    cost["isqrt"] += 1
    if H > b:
        return
    lo, hi = bounds(A, C, H)
    if hi-lo+1 > 4*b:
        return
    # 直接计算 Lean 的 cross，不假设 P 无平方因子。
    u = A % P
    for t in range(1, H):
        u = u*(A*t) % P
        u = u*(A*t+2) % P
        cost["cover_mul"] += 2
    for d in range(lo, hi+1):
        u = u*d % P
        cost["cover_mul"] += 1
    J = gcd(P, u)
    cost["gcd"] += 1
    if J < P:
        return A, C, P, H, lo, hi, J


def check(n, route, w, h, cost):
    A, C, P, H, lo, hi, J = route
    if not (0 < w < n and 0 <= h < n):
        return False
    cost["half_sq"] += A.bit_length()-2
    if pow(w, A//2, n) != n-1:
        return False
    v = trace(h, J, n, cost)
    return v != 2 and trace(v, P//J, n, cost) == 2


def verify(n, cert, cost=None):
    if cost is None:
        cost = Counter()
    b = n.bit_length()
    if type(cert) is not str or len(cert) != 2*b or any(c not in '01' for c in cert):
        return False
    w, h = int(cert[:b], 2), int(cert[b:], 2)
    if w >= n or h >= n:
        return False
    route = plan(n, cost)
    return bool(route and check(n, route, w, h, cost))


def generate(n, word=None, length=2, cost=None):
    if cost is None:
        cost = Counter()
    route = plan(n, cost)
    if route is None:
        return
    b = n.bit_length()
    A, C, P, H, lo, hi, J = route
    if word is None:
        word = randbits(b)
    if not 0 <= word < 1 << b or not 1 <= length <= n:
        raise ValueError()
    cost["bits"] += b
    for i in range(length):
        d = (word+i) % n
        cost["jacobi"] += 1
        if jacobi(d, n) != -1:
            continue
        cost["gcd"] += 1
        if gcd(1-d, n) != 1:
            return
        cost["inverse"] += 1
        v = 2*(1+d)*pow(1-d, -1, n) % n
        cost["ratio_mul"] += 1
        w = pow(d, C, n)
        cost["scalar_sq"] += C.bit_length()-1
        cost["scalar_mul"] += C.bit_count()-1
        h = trace(v, 2, n, cost)
        if check(n, route, w, h, cost):
            return format(w, f'0{b}b') + format(h, f'0{b}b')
        return


def segmented(A, C, H, sign=1):
    # 用多种独立必要条件压缩第二段。每个候选均保留公因子的实际重数。
    lo, hi = bounds(A, C, H)
    short = 1
    for f in range(2, H):
        short = short*f % C
    short = gcd(C, short)
    large = square = filtered = 1
    squares = {m: {j*j % m for j in range(m)} for m in (16, 9, 5, 7, 11)}
    for d in range(lo, hi+1):
        large = large*d % C
        delta = (C-A*d)**2 - 4*sign*d
        if delta < 0 or any(delta % m not in r for m, r in squares.items()):
            continue
        filtered = filtered*d % C
        v = gcd(C*C, d)
        if v < H*H:
            continue
        # 若 v 是平方则取根。否则保留与 C 的公因子。
        r = isqrt(v)
        u = r if r*r == v else gcd(v, C)
        square = lcm(square, u)
    return short, gcd(C, large), gcd(C, filtered), square
