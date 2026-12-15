"""负侧只在同一嵌入的偶数步插值。扭转数不计入顶幂次数。"""
from math import comb, gcd
from race_sext import Algebra, perfect, require
from race_jac import index, root_up, ceil


def mass(d, L):
    c = (d-1)//2
    # 固定极点支撑数。分子和分母的总次数都允许不足 c。
    j = min(c//2, L//2)
    return comb(L, j)*comb(c, j)*comb(L-j+c, c)


def layout(n):
    b, e = n.bit_length(), (2 if n%3 == 2 else 1)
    best = None
    d = 3
    while True:
        h = min(d, 3*index(n))
        D = e*d
        target = 1 << root_up(ceil(b*b*D, 3))
        limit = ceil(4*d, h)
        if mass(d, h*limit) > target:
            lo, hi = 0, limit
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mass(d, mid*h) > target:
                    hi = mid
                else:
                    lo = mid
            item = ((hi+1)*d, d, D, h, hi)
            if best is None or item < best:
                best = item
        if d >= b*b and best:
            return best[1:]
        d *= 3


def translations(n, l, h, cost):
    chosen, values = [], set()
    for a in range(1, min(n, h*l+1)):
        cost['choose'] += 1
        x = pow(a, h, n)
        if x not in values:
            chosen.append(a)
            values.add(x)
            if len(chosen) == l:
                break
    require(len(chosen) == l)
    w = 1
    for i, a in enumerate(chosen):
        w = w*a%n
        x = pow(a, h, n)
        for t in chosen[:i]:
            cost['pairs'] += 1
            w = w*(x-pow(t, h, n))%n
    require(gcd(n, w) == 1)
    return chosen


def twist(n, seed, cost):
    R = Algebra(n, seed, cost, False)
    d, D, h, l = layout(n)
    require(not perfect(n, cost))
    cost.update(degree=d, orbit=D, twist=h, shifts=l)
    shifts = translations(n, l, h, cost)
    R.degree = d
    rn = R.power(R.r, n)
    for a in shifts:
        t = R.const(a)
        cost['checked'] += 1
        require(R.power(R.add(R.r, t), n) == R.add(rn, t))
