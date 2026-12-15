"""奇素数幂分圆环的标准雅可比和、局部容量证书及分层计数验证器。"""
from bisect import bisect_left
from collections import Counter
from math import comb, gcd, isqrt
from flint import fmpz_mod_poly_ctx
from race_sext import require, Reject, perfect


def ceil(a, b):
    return -(-a//b)


def root_up(x):
    return isqrt(x-1)+1 if x else 0


def layer(m, ell):
    # 对外入口只使用筛得的素数。这里也查验塔的形状。
    require(ell >= 3 and ell%4 == 3 and all(ell%i for i in range(2, isqrt(ell)+1)))
    d = (ell-1)//2
    require(m > 0 and m%d == 0)
    u, k = m//d, 0
    while u%ell == 0:
        u //= ell
        k += 1
    require(u == 1)
    return ell**(k+1), k


def index(n, ell=3):
    require(n > 1 and n%ell != 0)
    r = (ell-1)//2
    d = next(j for j in range(1, r+1) if pow(n, j, ell) in (1, ell-1))
    z = pow(n, ell-1)-1
    h = r//d
    while z%(ell*ell) == 0:
        h *= ell
        z //= ell
    return h


def primes(limit):
    a = bytearray([1])*(limit+1)
    for i in range(2, limit+1):
        if a[i]:
            yield i
            if i*i <= limit:
                a[i*i::i] = bytes((limit-i*i)//i+1)


def symbol(p, C, ell=3):
    # 只找对应素数次非剩余，随后作离散对数表时直接计算每个元素的特征。
    a = next(i for i in range(2, p) if pow(i, (p-1)//ell, p) != 1)
    w = pow(a, (p-1)//C, p)
    table = sorted((pow(w, j, p), j) for j in range(C))
    require(all(x[0] != y[0] for x, y in zip(table, table[1:])))
    chi = [0]+[table[bisect_left(table, (pow(t, (p-1)//C, p),))][1] for t in range(1, p)]
    v = [0]*C
    for x in range(2, p):
        v[(chi[x]+chi[1-x])%C] += 1
    return w, v


class Cyclo:
    def __init__(self, n, m, cost, ell=3):
        require(n > 3 and gcd(n, 2*ell) == 1)
        self.n, self.m, self.cost = n, m, cost
        self.C, _ = layer(m, ell)
        self.ell = ell
        self.ctx = fmpz_mod_poly_ctx(n)
        self.one = self.ctx([1])
        x = self.ctx.gen()
        self.mod = sum((x**(i*(self.C//ell)) for i in range(ell)), self.ctx([]))

    def power(self, f, e):
        self.cost['squares'] += e.bit_length()-1
        self.cost['multiplies'] += e.bit_count()-1
        return f.pow_mod(e, self.mod)

    def autom(self, v, a):
        out = [0]*self.C
        for j, c in enumerate(v):
            out[j*a%self.C] = c
        return self.ctx(out)%self.mod

    def checked(self, p, v):
        # 外验必须先取规范和。这里单独保留顶验，便于拒绝伪造读数。
        require(p%self.C == 1 and self.n%p != 0)
        J = self.autom(v, 1)
        self.cost['tops'] += 1
        require(self.power(J, self.n) == self.autom(v, self.n))
        return J

    def canonical(self, p):
        # 调用方由筛表取得 p，绝不接收自报素数或任意系数。
        _, v = symbol(p, self.C, self.ell)
        self.cost['terms'] += p-2
        return self.checked(p, v)


def cap(n, m, ell=3):
    # 用全局 log n 上界消去 q 及余因子，向上取整保留共轭符号。
    I = gcd(index(n, ell), m)
    k = root_up(ceil(m*I*n.bit_length()**2, 3))
    return 1 << (I+k)


def order_trial(n, m, cost, ell=3):
    d = m//gcd(m, index(n, ell))
    s = 1 if pow(n, d, ell) == 1 else -1
    period = n**d-s
    rest = period
    parts = []
    for l in primes(n.bit_length()**2):
        cost['trial'] += 1
        if rest%l == 0:
            z = 1
            while rest%l == 0:
                rest //= l
                z *= l
            parts.append((l, z))
    return period, parts


def clear_residues(n, m, E, cost, ell=3):
    # 满轨道时见证素因子和对应余因子都在正负幂表里。只需扫描到平方根。
    top = isqrt(n)
    if gcd(m, index(n, ell)) != 1 or (top//E+1)*m > 4*n.bit_length():
        return False
    for i in range(m):
        for s in (1, -1):
            r = s*pow(n, i, E)%E
            for x in range(r, top+1, E):
                if x >= 2:
                    cost['check_factor'] += 1
                    require(n%x != 0)
    return True


def short(n, k, count, cost, ell=3, joint=False):
    # 只取一个小层。默认在每个 q 上取非一标签，可改用共同乘积。
    require(n > 3 and gcd(n, 6) == 1 and 0 <= k <= 3 and 1 <= count <= 12)
    m = (ell-1)//2*ell**k
    R = Cyclo(n, m, cost, ell)
    limit = cap(n, m, ell)
    e, parts = order_trial(n, m, cost, ell)
    link = R.one
    floor = 1
    for p in primes(300*m+100):
        if p%R.C != 1 or n%p == 0:
            continue
        J = R.canonical(p)
        # U=J²/p，短证书入口才需要该标量逆。
        cost['inverse'] += 1
        U = (J*J*pow(p, -1, n))%R.mod
        left = []
        for l, z in parts:
            f = R.power(U, e//l)-R.one
            if joint:
                # 所有降阶量的乘积保留同一几何点。不能把不同非零坐标直接拼接。
                candidate = (link*f)%R.mod
                cost['link'] += 1
                keep = not candidate.is_zero()
                if keep:
                    link = candidate
            else:
                cost['gcd'] += 1
                keep = gcd(n, *(int(x) for x in f.coeffs())) == 1
            if keep:
                floor *= z
            else:
                left.append((l, z))
        parts = left
        cost['bits'] = floor.bit_length()
        if floor > limit or clear_residues(n, m, floor, cost, ell):
            return
        count -= 1
        if not count:
            break
    raise Reject()


def verify(n, cert, cost=None, ell=3, joint=False):
    if type(n) is not int or n <= 3 or type(cert) is not str or len(cert) != 6:
        return False
    if any(t not in '01' for t in cert):
        return False
    if cost is None:
        cost = Counter()
    try:
        require(ell in (3, 7, 11, 19) and (ell == 3 or int(cert[:2], 2) <= 1))
        require(not perfect(n, cost))
        short(n, int(cert[:2], 2), int(cert[2:], 2), cost, ell, joint)
        return True
    except Reject:
        return False


def generate(n, cost=None, ell=3, joint=False):
    for k in (0, 1, 2, 3):
        cert = format(16*k+12, '06b')
        if verify(n, cert, cost, ell, joint):
            return cert


def loss(m, ell=3, mode="relative"):
    C, k = layer(m, ell)
    require(mode in ("legacy", "rankin", "relative"))
    if m == 1:
        return 1
    if mode == "relative":
        # 素数幂导子上实类群扩张单射，单位指数为一，使用精确的倍乘因子。
        j, a = 1, 2
        while a not in (1, C-1):
            a = 2*a%C
            j += 1
        require(m%j == 0)
        factor = ((1 << j)-(1 if a == 1 else -1))**(m//j)
        return ceil(2*C*m**m, (1 << m)*factor)
    require(ell == 3)
    Y = root_up(3**((2*k+1)*m))
    H = Y*(1+Y.bit_length())**(2*m-1)
    if mode == "rankin":
        r = max(1, (m-1).bit_length())
        H = min(H, (Y << ceil(Y.bit_length(), r))*(1+r)**(2*m))
    return H*root_up(m**m)


def enough(b, u, v, m, I, X, P, ell=3, mode="relative"):
    # 2^u≤V<2^v。只用整数计算，不可信任浮点对数。
    t = (m*(u-1)-1)//X.bit_length()
    if t <= 0:
        return False
    I = gcd(I, m)
    upper = I+root_up(ceil(4*m*I*v*(b-u), 3))
    return comb(m*P+t-1, t) > (loss(m, ell, mode) << upper)


def small_clear(n, B, cost):
    # 步长乘积树清除小因子，末块不足时多查几个整数。
    h = root_up(B)
    require(h*h < n)
    ctx = fmpz_mod_poly_ctx(n)
    row = [ctx([i, 1]) for i in range(1, h+1)]
    while len(row) > 1:
        row = [row[i]*row[i+1] for i in range(0, len(row)-1, 2)]+(
            row[-1:] if len(row)%2 else [])
    cost['small'] += h
    for y in row[0].multipoint_evaluate(list(range(0, h*h, h))):
        require(gcd(n, int(y)) == 1)


def count_plan(b, I, u0, ell=3, mode="relative"):
    require(mode in ("legacy", "rankin", "relative") and I >= 1 and 0 < u0 < b)
    fast = mode == "relative"
    require(fast or ell == 3)
    u, used = u0, set()
    N = root_up(b**3) if fast else root_up(root_up(b**7))
    while u < b:
        v = min(b, u+max(1, u//100))
        m = (ell-1)//2
        while m*u < (10**10 if fast else 100000)*I*b or (fast and m**200 < b):
            m *= ell
        require(m <= N)
        P = ceil(N, m)
        if fast:
            X = 1 << max(ceil(155*b.bit_length(), 100), ceil(2401*m.bit_length(), 1000))
        else:
            X = 1 << max(ceil(9*b.bit_length(), 5), ceil(49*m.bit_length(), 20))
        require(enough(b, u, v, m, I, X, P, ell, mode))
        used.add((m, X, P))
        u = v
    return sorted(used)


def choose(n, mode="relative"):
    b = n.bit_length()
    limit = max(7, isqrt((b.bit_length()-1)**3)) if mode == "relative" else 3
    for ell in primes(limit):
        if ell%4 == 3:
            require(n%ell)
            I = index(n, ell)
            if I**100 <= b:
                return ell, I
    raise Reject()


def replay_plan(n, ell, plan, cost, supplied=None):
    # 计划只由外验本地重算。可选的逐层记录也必须完全相符。
    if supplied is not None:
        require(type(supplied) is tuple and tuple(plan) == supplied)
    for m, X, P in plan:
        R = Cyclo(n, m, cost, ell)
        for p in primes(X):
            if p%R.C == 1 and n%p:
                R.canonical(p)
                P -= 1
                if not P:
                    break
        require(P == 0)


def counted(n, cert, cost=None, mode="relative"):
    # 固定一位证书。策略由验证器选定，不从证书读取参数或系数。
    if type(n) is not int or n <= 3 or gcd(n, 6) != 1 or type(cert) is not str or cert != '1':
        return False
    if cost is None:
        cost = Counter()
    try:
        b = n.bit_length()
        ell, I = choose(n, mode)
        u0 = (5*(b.bit_length()-1) if mode == "relative" else 53*(b.bit_length()-1)//10)
        B = 1 << u0
        require(4*B < n and not perfect(n, cost))
        plan = count_plan(b, I, u0, ell, mode)
        small_clear(n, B, cost)
        replay_plan(n, ell, plan, cost)
        return True
    except Reject:
        return False


def generate_counted(n, cost=None, mode="relative"):
    if counted(n, '1', cost, mode):
        return '1'
