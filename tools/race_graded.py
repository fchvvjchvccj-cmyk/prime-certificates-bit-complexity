"""分档制证研究复核。有限参数与渐近构造分开，不把原型视为冻结验证器。"""
from collections import Counter
from itertools import product
from math import comb, gcd, isqrt, lcm

from flint import fmpz, fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly

from race_jac import primes, ceil, root_up, require, Reject, perfect, symbol
from race_jac_blocks import PeriodTrace, jacobi_blocks, norm_by_doubling, fold, invert_poly, act
from race_period import kummer, covers
from race_split import signed_order


def bands(b, start, shared=False):
    """覆盖所有可能的最小素因子，分档端点全为整数。"""
    stop = (b+1)//2
    cut = up(b, 2, 3) if shared else stop
    j = start
    while j < min(stop, cut):
        end = min(2*j, stop, cut)
        yield j, end, False
        j = end
    # 尾部复用导子和顶验，仍须逐个倍增区间验容量。
    while j < stop:
        end = min(2*j, stop)
        yield j, end, True
        j = end


def up(b, num, den):
    return int((fmpz(b)**num-1).root(den))+1


def sizes(b, j, tail=False):
    w = (2*b-1).bit_length()
    z = 1 << root_up(w)
    threshold = up(b, 1, 3)*w**4 if tail else ceil(b*w**4, j)
    y = b*threshold**2*z**12
    return threshold, y, up(y, 9, 4), up(b, 5, 6) if tail else j


def capacity(b, lo, hi, r, m, d, count, upper):
    """一档只付一次组合比较，不枚举档内未知因子或所有位长。"""
    require(d > 0 and m % d == 0 and lo > 2 and lo < hi)
    t = min(m*count, m*lo//(2*upper.bit_length()))
    cap = m//d + root_up(ceil(4*m*m*hi*b, d))
    return t-1 > 9*m*r.bit_length()+cap


def progression(r, lo, hi):
    """筛素数 1+tr，首个划掉的位置至少是筛素数的平方。"""
    low = max(1, ceil(lo-1, r))
    high = (hi-1)//r
    if high < low:
        return []
    mask = bytearray([1])*(high-low+1)
    for ell in primes(isqrt(hi)):
        if r % ell == 0:
            continue
        left = max(low, ceil(ell*ell-1, r))
        t = left + (-pow(r, -1, ell)-left) % ell
        if t <= high:
            mask[t-low::ell] = bytes(1+(high-t)//ell)
    return [1+r*(low+i) for i, keep in enumerate(mask) if keep]


def factors(m):
    """仅用于导子及群阶，试除的上限由公开输入限定。"""
    result = {}
    for a in primes(isqrt(m)):
        if a*a > m:
            break
        while m % a == 0:
            result[a] = result.get(a, 0)+1
            m //= a
    if m > 1:
        result[m] = 1
    return result


def halves(n, r, t, threshold):
    """t 为奇素数，检查两种投影，不假定大域中的阶直接继承。"""
    require(r > 3 and r % 4 == 3 and factors(r) == {r: 1} and n % r)
    require(t >= max(3, threshold) and t < r and factors(t) == {t: 1})
    z, rem = divmod((r-1)//2, t)
    require(not rem and z % t)
    for h in (t, z):
        d, _ = signed_order(pow(n, h, r), r)
        if d >= threshold:
            return h, d
    raise Reject()


def pick(n, r, floor, y, z, x, count):
    """从 r 重建靠近平方根的标签、子域和等差筛。失败只淘汰本次抽样。"""
    require(y < 2*r <= 2*y and r % 4 == 3 and n % r)
    first = ceil(root_up(y), z)
    for t, exp in sorted(factors((r-1)//2).items()):
        if exp != 1 or not first <= t <= 2*first or t < floor:
            continue
        h, d = halves(n, r, t, floor)
        ps = progression(r, ceil(x, 2), x)[:count]
        require(len(ps) == count and all(n % p for p in ps))
        return h, d, ps
    raise Reject()


def draw(n, floor, y, z, x, count, words):
    """调用方只提供有界盲抽字。返回首个好导子，外验仍需独立调用 pick。"""
    for word in words:
        require(0 <= word < 1 << y.bit_length())
        try:
            pick(n, word, floor, y, z, x, count)
            return word
        except Reject:
            continue
    return None


def layout(r, h):
    """用 r−1 的完整分解查本原根，按幂序分配陪集标签。"""
    require(r >= 3 and factors(r) == {r: 1} and 0 < h < r and (r-1) % (2*h) == 0)
    divisors = factors(r-1)
    g = next(i for i in range(2, r) if all(pow(i, (r-1)//p, r) != 1 for p in divisors))
    D = (r-1)//h
    slot, reps, x = [-1]*r, [0]*D, 1
    for j in range(r-1):
        slot[x] = j % D
        if j < D:
            reps[j] = x
        x = x*g % r
    return pow(g, D, r), slot, reps


def operator(r, h, slot):
    """第 j 列是 ηη_j，指数零对应的标量需在所有行扣除。"""
    D = (r-1)//h
    a = [[0]*D for _ in range(D)]
    for c in range(1, r-1):
        a[slot[c+1]][slot[c]] += 1
    for row in a:
        row[slot[r-1]] -= h
    return fmpz_mat(a)


def reduce_mat(A, n):
    return fmpz_mat(A.nrows(), A.ncols(), [int(x) % n for x in A.entries()])


def krylov(A, n):
    """整数乘法后逐项模 n。每次倍增都从已有列开始。"""
    D = A.nrows()
    K = fmpz_mat([[-1] for _ in range(D)])
    while K.ncols() < D+1:
        T = reduce_mat(A*K, n)
        K = fmpz_mat([u+v for u, v in zip(K.tolist(), T.tolist())])
        if K.ncols() < D+1:
            A = reduce_mat(A*A, n)
    return [[int(K[i, j]) % n for i in range(D)] for j in range(D+1)]


class Doubled(PeriodTrace):
    """只复用迹换基和回代，构造过程不依赖旧的长全环幂列。"""
    def __init__(self, n, r, h):
        require(n > 1 and gcd(n, r) == 1)
        self.n, self.r, self.h = n, r, h
        self.gen, self.slot, self.reps = layout(r, h)
        self.D = D = len(self.reps)
        self.ctx = ctx = fmpz_mod_poly_ctx(n)
        self.cols = krylov(operator(r, h, self.slot), n)
        sums = [-sum(c) % n for c in self.cols]
        coeff = [1]
        for i in range(1, D+1):
            require(gcd(i, n) == 1)
            coeff.append(-sum(coeff[j]*sums[i-j] for j in range(i))*pow(i,-1,n) % n)
        self.f = ctx(coeff[::-1])
        require(not any(self.evaluate(self.f)))
        self.dual = invert_poly(self.f.derivative(), self.f, n, ctx)
        require((self.f.derivative()*self.dual) % self.f == ctx([1]))

    def top(self, p):
        require(p % self.r == 1 and self.n % p)
        raw = self.ctx(jacobi_blocks(p, self.r)[1])
        v = norm_by_doubling(raw, self.gen, self.h, self.r, self.ctx)
        require(self.convert(v).pow_mod(self.n, self.f) ==
                self.convert(act(v, self.n % self.r, self.r, self.ctx)))


def finite(n, cert):
    """131 位回归专用。沿用旧版严格矩形和相对类数门槛。"""
    if type(cert) is not str or type(n) is not int or n.bit_length() != 131:
        return False
    try:
        require(n % 2 and len(cert) == 271 and not set(cert)-set("01"))
        require(not perfect(n, Counter()))
        r = int(cert[:9], 2)
        require(r == 271)
        # 该例 3³ 整除 r−1，不属于一次素因子备选，必须直接重算阶。
        h = 3
        d, _ = signed_order(pow(n, h, r), r)
        digits = [int(cert[9:140], 2), int(cert[140:], 2)]
        kummer(n, 1, 10010, 63, digits, Counter())
        ps = progression(r, 2, 260000)[:83]
        require(len(ps) == 83 and covers(131, 63, 45, d, r, h, ps))
        field = Doubled(n, r, h)
        for p in ps:
            field.top(p)
        return True
    except (Reject, ValueError):
        return False


def audit():
    count = Counter()
    for x in (49, 121, 625, 2701, 9999):
        table = list(primes(x))
        for r in primes(199):
            for lo in (2, ceil(x, 2), x-2):
                assert progression(r, lo, x) == [p for p in table if p >= lo and (p-1) % r == 0]
                count['sieve'] += 1
    for r in primes(180):
        if r == 2:
            continue
        for h in range(1, r, 2):
            if (r-1) % h:
                continue
            gen, slot, reps = layout(r, h)
            A = operator(r, h, slot)
            D = len(reps)
            eta = fmpz_poly([int(i == 0) for i in slot])
            for j in range(D):
                v = fold(eta, fmpz_poly([int(i == j) for i in slot]), r)
                assert all(A[i, j] == v[a]-v[0] for i, a in enumerate(reps))
                count['operator_columns'] += 1
            for n in (15, 125, 101*103, 65537):
                cols = krylov(A, n)
                v = fmpz_poly([1])
                for col in cols:
                    assert col == [int(v[a]-v[0]) % n for a in reps]
                    v = fold(v, eta, r)
                    count['krylov_columns'] += 1
                if gcd(n, r) != 1:
                    continue
                try:
                    new = Doubled(n, r, h)
                except (Reject, ValueError):
                    assert n != 65537
                    count['refusal'] += 1
                    continue
                old = PeriodTrace(n, r, h)
                assert new.f == old.f
                p = next(p for p in progression(r, 2, 50000) if n % p)
                ctx = new.ctx
                w, c = jacobi_blocks(p, r)
                assert (w, c) == symbol(p, r, r)
                v = norm_by_doubling(ctx(c), gen, h, r, ctx)
                assert old.convert(v) == new.convert(v)
                lhs = new.convert(v).pow_mod(n, new.f)
                assert lhs.compose_mod(old.eta, old.phi) == (v % old.phi).pow_mod(n, old.phi)
                count['prime' if n == 65537 else 'composite'] += 1
                count['even_half'] += int(D % 4 == 0)
        if r % 4 == 3 and r > 3:
            for t, exp in factors((r-1)//2).items():
                if exp != 1:
                    continue
                for n in range(1, r):
                    d = signed_order(n, r)[0]
                    if d < 2:
                        continue
                    h, v = halves(n, r, t, min(t, d))
                    assert v >= min(t, d) and v == d//gcd(d, h)
                    count['projection'] += 1
    print('交叉检查', count)
    assert min(count.values()) > 0
    # 枚举实际轨道扩大的反例，要求最小素因子和补因子不同。
    for r in primes(100):
        if r < 7:
            continue
        for q, y in product(primes(50), repeat=2):
            if not 2 < q < y or r in (q, y):
                continue
            n = q*y
            d = signed_order(n, r)[0]
            a = lcm(signed_order(q, r)[0], signed_order(y, r)[0])
            if d == 1 and a > d and pow(q, 1, r) not in (1, r-1):
                print('轨道反例', r, q, y, d, a)
                return
    raise AssertionError("缺少轨道反例")


def bounds():
    totals = Counter()
    for b in range(9, 2001):
        for shared in (True, False):
            start = root_up(b)
            zones = list(bands(b, start, shared))
            assert [k for lo, hi, _ in zones for k in range(lo, hi)] == list(range(start, (b+1)//2))
            totals['schedules'] += 1
    for w in (512, 1024, 4096):
        b = 1 << w
        z = 1 << root_up(w+1)
        u = root_up(b)*z**10
        for shared in (True, False):
            assert u < (b+1)//2
            for j, end, tail in bands(b, u, shared):
                threshold, y, x, p = sizes(b, j, tail)
                limit = 2*z**3*max(up(y, 3, 10), threshold**2) if shared else root_up(y)*z
                assert limit*(2*y).bit_length() < b-1
                assert capacity(b, j, end, y, threshold, threshold, p, x)
                totals['integer_margins'] += 1
                if shared and tail and w == 4096 and j == up(b, 2, 3):
                    assert not capacity(b, j, (b+1)//2, y, threshold, threshold, p, x)
                    totals['rejected_single_box'] += 1
    for C, D, e in product(range(2, 18), range(2, 18), range(2, 170)):
        for a in range((2*e-1)//C+1):
            k = e//(1+a)
            if C*a+D*k < 2*e:
                assert C*D < 4*e
                totals['rectangles'] += 1
    for R in range(1, 5):
        for t in range(6):
            vectors = [v for v in product(range(-t, t+1), repeat=R) if sum(map(abs, v)) <= t]
            assert len(vectors) == sum(2**i*comb(R, i)*comb(t, i) for i in range(min(R,t)+1))
            assert len(vectors) <= comb(2*R+t, t)
            totals['signed_balls'] += 1
    print('整数门槛', totals)


def hybrid():
    n = 1361129467683753853853498429727073175131
    cert = format(271, '09b')+format(2, '0262b')
    assert finite(n, cert)
    cases = [None, '', cert[1:], cert+'0', cert+'1'*1000000, 'x'+cert[1:],
             '0'*len(cert), '1'*len(cert), cert[:9]+'0'*262]
    for i in range(9):
        cases.append(cert[:i]+str(1-int(cert[i]))+cert[i+1:])
    for v in cases:
        assert not finite(n, v)
    for v in (n-1, 5*((1 << 128)+1), 1361129467683753853853498429727072874831):
        assert not finite(v, cert)
    print('131 位混合回归通过，负对照', len(cases)+3)


def selection():
    n = 65537
    for y, z in ((256, 2), (1024, 4), (4096, 4)):
        # 小规模特意放宽幂次与位长门槛，只复核候选分类和重建。
        args = (2, y, z, 12*y, 1)
        valid = []
        for r in range(y//2+1, y+1):
            try:
                h, d, ps = pick(n, r, *args)
            except Reject:
                continue
            assert ps == [p for p in primes(12*y) if p >= 6*y and (p-1) % r == 0][:1]
            assert d == signed_order(pow(n, h, r), r)[0] >= 2
            valid.append(r)
        assert valid and draw(n, *args, [0, 2, 4, valid[0]]) == valid[0]
        assert draw(n, *args, [0, 2, 4, y+1]) is None
        print('导子测试', y, len(valid), valid[0])
    # 旧实例的子群取 3 时完整的三次幂不满足互素筛选。
    try:
        halves(n, 271, 3, 3)
        raise AssertionError("漏掉了重复因子")
    except Reject:
        pass


if __name__ == '__main__':
    from sys import argv
    actions = dict(audit=audit, bounds=bounds, hybrid=hybrid, selection=selection)
    for key in argv[1:] or actions:
        actions[key]()
