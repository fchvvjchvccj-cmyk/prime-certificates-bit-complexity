"""第四十轮。分布标签只用于供给证明，证书仅携带每档的导子。"""
from collections import Counter
from fractions import Fraction
from math import gcd, prod
from secrets import randbits
from typing import NamedTuple

from race_lift import (Tower, Reject, require, prime, field, perfect, kummer,
                       small_parameters, progression, ceil, root_up)
from race_lift_many import smallest, decompose
from race_period import up


class Row(NamedTuple):
    j: int
    y: int
    x: int
    lower: int
    upper: int
    square: int
    goal: int
    step: int


def smooth_count(y, g, need):
    # 此筛计算只使用短整数，不能读取 n。
    spf = smallest(y)
    cap = up(y, g.numerator, g.denominator)
    cap -= int(cap**g.denominator > y**g.numerator)
    count = 0
    for r in range(y//2+1, y+1):
        if spf[r] != r:
            continue
        t = r-1
        while t > 1 and spf[t] <= cap:
            t //= spf[t]
        if t == 1:
            count += 1
            if count >= need:
                break
    return count


def rows(b, g, dynamic):
    w = (2*b-1).bit_length()
    z = 1 << root_up(w)
    p, q = g.numerator, g.denominator
    j = up(b, p, 2*q)
    power = up(b, p, q)
    target = up(b, 2*q-p, 2*q)
    require(2*j < b)
    while 2*j < b:
        y = ceil(b**3*z**12, j*j)
        x = y*y*z*z
        require(x.bit_length() < b)
        side = b**(q-p) <= j**q
        if dynamic and side:
            need = ceil(y, w*w)
            require(smooth_count(y, g, need) >= need)
        lower = ceil(b*w**4, j)
        upper = lower*power*z**12*w**4
        yield Row(j, y, x, lower, upper, z, ceil(target, j),
                  up(b, 46 if side else 1, 100))
        j *= 2


def plan(n, version):
    require(type(n) is int and n >= 5 and n % 2 == 1)
    b, w = n.bit_length(), (2*n.bit_length()-1).bit_length()
    if version == "limit":
        grid = (Fraction(i, 1000*w) for i in range(274*w, 278*w+1))
    else:
        require(version in ("direct", "triple"))
        grid = [Fraction(".2844" if version == "direct" else ".278")]
    for g in grid:
        try:
            schedule = list(rows(b, g, version == "limit"))
        except Reject:
            continue
        k, e = small_parameters(b, schedule[0].j)
        require(n > k+1)
        return k, e, schedule
    raise Reject()


def pick(good, lower, upper):
    # 只有先排好降序，越界时才能断定已用的全是大标签。
    require(1 < lower <= upper)
    for p in good:
        if lower <= p <= upper:
            return p
    m = 1
    for p in sorted(good, reverse=True):
        if p < lower:
            m *= p
            if m >= lower:
                require(m <= upper)
                return m
    raise Reject()


def path(x, r, fac, row):
    require(0 < x < r and 2 in fac)
    require(prod(l**(e//2) for l, e in fac.items()) <= row.square)
    good = [l for l, e in sorted(fac.items()) if l > 2 and e == 1
            and pow(x, (r-1)//l, r) != 1]
    M = pick(good, row.lower, row.upper)
    D = (1 << fac[2])*M
    h = (r-1)//D
    require(h*D == r-1 and h % 2 and gcd(M, h) == 1)
    v, d = pow(x, h, r), D//2
    require(pow(v, d, r) in (1, r-1))
    while d % 2 == 0 and pow(v, d//2, r) in (1, r-1):
        d //= 2
    require(d % M == 0 and all(pow(v, d//p, r) not in (1, r-1)
                                 for p in fac if d % p == 0))
    chain, F = [], 1
    for p, e in sorted(fac.items()):
        if p == 2 or p > row.step or M % p == 0:
            continue
        for _ in range(e):
            if F >= row.goal:
                break
            chain.append(p)
            F *= p
    require(F >= row.goal and h % F == 0)
    return D, d, chain or [1]


def select(n, row, r):
    require(row.y < 2*r <= 2*row.y and r > 2 and prime(r))
    D, d, steps = path(n % r, r, decompose(r-1), row)
    j, b, m = row.j, n.bit_length(), D//2
    w = (2*b-1).bit_length()
    count = w**4*(1+root_up(ceil(j*b, d)))
    s = min(m*count, m*j//(2*row.x.bit_length()))
    L = m//d+root_up(ceil(8*m*m*j*b, d))
    require(j > 2 and 2 <= s <= m*count and m+s*row.x.bit_length() < m*j)
    require(s-1 > 9*m*r.bit_length()+L)
    ps = []
    for p in progression(row.x, r):
        require(n % p)
        ps.append(p)
        if len(ps) == count:
            break
    require(len(ps) == count)
    return D, steps, ps


def verify(n, cert, version="triple"):
    try:
        k, e, schedule = plan(n, version)
        b = n.bit_length()
        size = 2*k*b+sum(row.y.bit_length() for row in schedule)
        require(type(cert) is str and len(cert) == size and not set(cert)-set("01"))
        require(not perfect(n, Counter()))
        fields = [int(cert[i:i+b], 2) for i in range(0, 2*k*b, b)]
        kummer(n, k, e, schedule[0].j, fields, Counter())
        pos = 2*k*b
        for row in schedule:
            width = row.y.bit_length()
            r = int(cert[pos:pos+width], 2)
            pos += width
            D, steps, ps = select(n, row, r)
            ring = Tower(n, r, D, steps, ps[0], row.x)
            require(all(ring.top(p) for p in ps))
        return True
    except (ValueError, Reject):
        return False


def attempt(n, draw=randbits, version="triple"):
    try:
        k, _, schedule = plan(n, version)
        b = n.bit_length()
        word = draw(2*k*b+2)
        cert = []
        for _ in range(2*k):
            word, digit = divmod(word, n)
            cert.append(field(digit, b))
        for row in schedule:
            width = row.y.bit_length()
            for _ in range(row.square):
                r = draw(width)
                try:
                    select(n, row, r)
                except Reject:
                    continue
                cert.append(field(r, width))
                break
            else:
                return None
        result = "".join(cert)
        if verify(n, result, version):
            return result
    except Reject:
        pass
    return None
