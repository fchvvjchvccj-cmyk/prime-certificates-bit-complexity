"""第三十六轮。精确轨道、公开标签与多个导子的共同余类。"""
from collections import Counter
from math import gcd, isqrt, lcm, prod
from race_jac import Cyclo, Reject, require, primes, order_trial, layer


def signed_order(n, C):
    require(C > 2 and gcd(n, C) == 1)
    x = n % C
    d = 1
    while x not in (1, C-1):
        x = x*n % C
        d += 1
    return d, 1 if x == 1 else -1


def local(n, q, C, m):
    # 研究用，调用方给真实素因子、导子及半次数。验证器不读 q。
    require(n % q == 0 and gcd(n, 2*C) == 1)
    d, s = signed_order(n, C)
    rows = {sign*pow(n, j, C) % C: (j, sign) for j in range(d) for sign in (-1, 1)}
    a, x = 1, q % C
    while x not in rows:
        a, x = a+1, x*q % C
    c, sign = rows[x]
    require(m % (a*d) == 0)
    K = gcd(n**d-s, q**a-sign*n**c)
    I = m//(a*d)
    return d, s, a, c, sign, I, K, K**I


def split(n, q):
    r = n//q
    require(1 < q < n and q*r == n)
    g = gcd(n-1, q-1)
    u, v = (q-1)//g, (r-1)//g
    require(g == gcd(n-1, r-1) == gcd(q-1, r-1))
    require(gcd(u, v) == 1 and n+1-q-r == g*g*u*v)
    return g, u, v


def recover(n, limit):
    # 未知公因子，枚举归一化小乘子。判别式平方后仍重乘。
    for u in range(1, isqrt(limit)+1):
        for v in range(u, limit//u+1):
            if gcd(u, v) != 1:
                continue
            z = isqrt((u-v)**2+4*u*v*n)
            g = (z-u-v)//(2*u*v)
            if g > 0 and (1+g*u)*(1+g*v) == n:
                return 1+g*u


def smooth(n, base, bound, cost, all_factors=True):
    # 对发现的每个素数取完整重数，用互补乘积树共享主幂。
    require(1 < base < n)
    tags = [p for p in primes(bound) if (n-1) % p == 0]

    def power(a, e):
        cost['scalar_bits'] += e.bit_length()
        return pow(a, e, n)

    def visit(a, ps):
        if len(ps) == 1:
            p = ps[0]
            w = p
            while (n-1) % (w*p) == 0:
                w *= p
            return [(w, a-1)]
        mid = len(ps)//2
        x, y = ps[:mid], ps[mid:]
        return visit(power(a, prod(y)), x)+visit(power(a, prod(x)), y)

    if not tags:
        return 1
    z = power(base, (n-1)//prod(tags))
    require(power(z, prod(tags)) == 1)
    link, E = 1, 1
    for w, f in visit(z, tags):
        candidate = link*f % n
        if (gcd(n, candidate) == 1 if all_factors else candidate != 0):
            E *= w
            link = candidate
    return E


def merge(A, B, cap):
    # 兼容的余类才合并，公因子只计一次。
    a, R = A
    b, S = B
    g = gcd(a, b)
    require(len(R)*len(S) <= cap)
    h = pow(a//g, -1, b//g)
    return lcm(a, b), {x+a*((y-x)//g*h % (b//g)) for x in R for y in S if (y-x) % g == 0}


def tower(n, ell, m, cost):
    C, _ = layer(m, ell)
    d, _ = signed_order(n, C)
    period, tags = order_trial(n, m, cost, ell)
    R = Cyclo(n, m, cost, ell)
    E = 1
    for p in [p for p in primes(100*C) if p % C == 1 and n % p][:4]:
        J = R.canonical(p)
        U = J*J*pow(p, -1, n) % R.mod
        remaining = []
        for l, w in tags:
            f = R.power(U, period//l)-R.one
            if gcd(n, *(int(x) for x in f.coeffs())) == 1:
                E *= w
            else:
                remaining.append((l, w))
        tags = remaining
    # q^a=±n^c 在两个模数上用同一对符号和指数。满轨道时 a=1。
    if d == m:
        L = lcm(C, E)
        return L, {s*pow(n, i, L) % L for s in (1, -1) for i in range(d)}
    require(E*C <= 50000)
    out = set()
    for x in range(1, lcm(C, E)):
        if gcd(x, C*E) != 1:
            continue
        a = next(i for i in range(1, m+1) if pow(x, i*d, C) in (1, C-1))
        if any((pow(x, a, lcm(C, E))-s*pow(n, i, lcm(C, E))) % lcm(C, E) == 0
               for s in (1, -1) for i in range(d)):
            out.add(x)
    return lcm(C, E), out


def joint(n, cert, catalogue, bound=2, cost=None):
    # 导子目录及上限由验方固定。只接受一个定宽底数字段。
    if type(n) is not int or n < 5 or n % 2 == 0 or type(cert) is not str:
        return False
    if len(cert) != n.bit_length() or set(cert)-set('01'):
        return False
    if cost is None:
        cost = Counter()
    try:
        E = smooth(n, int(cert, 2), bound, cost)
        A = E, {1 % E}
        for ell, m in catalogue:
            require(n % ell)
            A = merge(A, tower(n, ell, m, cost), 50000)
        L, rows = A
        top = isqrt(n)
        cost.update(modulus=L, rows=len(rows))
        require(rows and len(rows)*(top//L+1) <= 8*n.bit_length())
        for x in rows:
            for y in range(x, top+1, L):
                if y > 1:
                    cost['divisions'] += 1
                    require(n % y)
        return True
    except Reject:
        return False
