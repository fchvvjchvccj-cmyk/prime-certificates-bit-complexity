"""多层扩展的形状筛与真实标签选择。全表阶段的输入只有短整数。"""
from math import gcd, prod, isqrt
from race_lift import (Tower, ceil, root_up, require, Reject, prime, factors, fmpz,
                       progression)


def bounds(y, level):
    # 总标签指数在 5/8−2/L 与 5/8−1/L 之间。
    k = 4*level
    a = fmpz(y)**(5*level-16)
    low = a.root(8*level*k)
    high = (fmpz(y)**(5*level-8)).root(8*level*k)
    return k, int(low)+int(low**(8*level*k) < a), int(high)


def smallest(y):
    spf = list(range(y+1))
    for p in range(2, isqrt(y)+1):
        if spf[p] == p:
            for j in range(p*p, y+1, p):
                if spf[j] == j:
                    spf[j] = p
    return spf


def shape(fac, zone, cap):
    square = prod(p**(e//2) for p, e in fac.items())
    if square > cap:
        return None
    if zone is None:
        return []
    k, low, high = zone
    ls = sorted(p for p, e in fac.items() if e == 1 and p > 2 and low <= p <= high)
    return ls[:k] if len(ls) >= k else None


def census(spf, zone, cap, need):
    y = len(spf)-1
    found = 0
    for r in range(max(3, (y//2) | 1), y+1, 2):
        if spf[r] != r:
            continue
        k, fac = r-1, {}
        while k > 1:
            p = spf[k]
            fac[p] = fac.get(p, 0)+1
            k //= p
        if shape(fac, zone, cap) is not None:
            found += 1
            if found >= need:
                break
    return found


def choose_level(y, w, cap):
    spf = smallest(y)
    need = ceil(y, w*w)
    for level in range(isqrt(w), 15, -1):
        zone = bounds(y, level)
        if census(spf, zone, cap, need) >= need:
            return zone
    raise Reject()


def decompose(k):
    fac = {}
    for l in factors(k):
        while k % l == 0:
            fac[l] = fac.get(l, 0)+1
            k //= l
    return fac


def path(x, r, fac, tags, lower, goal):
    """只对已抽中的素导子检查真实阶，返回最终次数、正负阶和范数各步。"""
    require(0 < x < r and 2 in fac)
    good = sorted(p for p, e in fac.items() if p != 2 and e == 1 and pow(x, (r-1)//p, r) != 1)
    require(prod(good) >= lower)
    if tags:
        M = prod(p for p in good if p not in tags)
        supply = []
        for p in tags:
            if M < lower and p in good:
                M *= p
            else:
                supply.append(p)
    else:
        M = next((p for p in good if p >= lower), 1)
        if M < lower:
            for p in good:
                M *= p
                if M >= lower:
                    break
        supply = [p for p, e in fac.items() if p != 2 and M % p for _ in range(e)]
    D = (1 << fac[2])*M
    h = (r-1)//D
    require(D*h == r-1 and h % 2 and gcd(h, M) == 1 and M >= lower)
    z, d = pow(x, h, r), D//2
    require(pow(z, d, r) in (1, r-1))
    while d % 2 == 0 and pow(z, d//2, r) in (1, r-1):
        d //= 2
    require(d % M == 0 and all(pow(z, d//p, r) not in (1, r-1) for p in factors(M)))
    used, chain = 1, []
    for p in supply:
        if used >= goal:
            break
        used *= p
        chain.append(p)
    require(used >= goal and h % used == 0)
    return D, d, chain or [1]


def bands(b):
    w = (2*b-1).bit_length()
    cap = 1 << root_up(w)
    u = int((fmpz(b)**3-1).root(20))+1
    j = u
    while 2*j < b:
        y = ceil(b**3*cap**12, j*j)
        x = y*y*cap**2
        require(x.bit_length() < b)
        zone = choose_level(y, w, cap) if b**7 >= j**10 else None
        # 目标为 b^(17/20)/J 向上取整。
        goal = ceil(int((fmpz(b)**17-1).root(20))+1, j)
        yield j, ceil(b*w**4, j), y, cap, zone, goal, x
        j *= 2


def select(n, row, r):
    j, lower, y, cap, zone, goal, x = row
    require(y <= 2*r <= 2*y and r > 2 and prime(r) and n > x)
    fac = decompose(r-1)
    tags = shape(fac, zone, cap)
    require(tags is not None)
    if zone is None:
        require(max(fac)**10 <= y**3)
    D, d, chain = path(n % r, r, fac, tags, lower, goal)
    m, b = D//2, n.bit_length()
    w = (2*b-1).bit_length()
    count = w**4*(1+root_up(ceil(j*b, d)))
    s = min(m*count, m*j//(2*x.bit_length()))
    L = m//d+root_up(ceil(8*m*m*j*b, d))
    require(2 <= s and m+s*x.bit_length() < m*j and s-1 > 9*m*r.bit_length()+L)
    ps = []
    for p in progression(x, r):
        require(n % p)
        ps.append(p)
        if len(ps) == count:
            break
    require(len(ps) == count)
    return D, chain, ps


def check_tops(n, r, selected, x):
    D, chain, ps = selected
    K = Tower(n, r, D, chain, ps[0], x)
    return all(K.top(p) for p in ps)
