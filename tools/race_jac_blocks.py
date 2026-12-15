"""核对分块阶乘恢复雅可比和、子域范数及迹换基。仅用于研究，不是素性验证器。"""
from math import gcd, isqrt

from flint import fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly
from race_jac import primes, symbol


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def spaced_factorials(p, r):
    """输入为素数且 r 整除 p−1，返回模 p 的所有 (j·(p−1)/r)!。"""
    k = (p - 1) // r
    step = isqrt(p)
    ctx = fmpz_mod_poly_ctx(p)

    def segment(lo, hi):
        if hi - lo == 1:
            return ctx([lo, 1])
        mid = (lo + hi) // 2
        return segment(lo, mid) * segment(mid, hi)

    # 将每段剩余的短尾按二进制拆分，同一长度共用一棵多点求值树。
    blocks, tail = divmod(k, step)
    acc = [1] * r
    if blocks:
        vals = segment(1, step + 1).multipoint_evaluate(
            [i * k + j * step for i in range(r) for j in range(blocks)])
        for j, v in enumerate(vals):
            acc[j // blocks] = acc[j // blocks] * int(v) % p
    offset = k - tail
    for bit in reversed(range(tail.bit_length())):
        width = 1 << bit
        if tail & width:
            vals = segment(1, width + 1).multipoint_evaluate(
                [i * k + offset for i in range(r)])
            acc = [x * int(y) % p for x, y in zip(acc, vals)]
            offset += width
    out = [1]
    for v in acc:
        out.append(out[-1] * v % p)
    return out


def jacobi_blocks(p, r):
    """调用方从素数表选取 p、奇素数 r。特征方向与 race_jac.symbol 一致。"""
    check(2 < r < p and r % 2 and (p - 1) % r == 0, "导子不合格")
    k = (p - 1) // r
    w = next(v for i in range(2, k + 2) if (v := pow(i, k, p)) != 1)
    fact = spaced_factorials(p, r)
    values = [p - 2] + [0] * (r - 1)
    for a in range((r + 1) // 2, r):
        denom = fact[r - a] * fact[2 * a - r] % p
        values[a] = -fact[a] * pow(denom, -1, p) % p
    # -aj = ((a-j)^2-a^2-j^2)/2 模 r。用一次循环卷积做逆变换。
    ctx = fmpz_mod_poly_ctx(p)
    chirp = [pow(w, (i * i * ((r + 1) // 2)) % r, p) for i in range(r)]
    inv = [pow(c, -1, p) for c in chirp]
    poly = ctx([x * y % p for x, y in zip(values, inv)]) * ctx(chirp)
    poly = poly.truncate(r) + poly.right_shift(r)
    scale = pow(r, -1, p)
    counts = [int(poly[j]) * inv[j] * scale % p for j in range(r)]
    check(sum(counts) == p - 2, "零频或反演不符")
    return w, counts


def fold(a, b, r):
    v = a * b
    return v.truncate(r) + v.right_shift(r)


def act(poly, unit, r, ctx):
    vec = [0] * r
    for j, c in enumerate(poly.coeffs()):
        vec[unit * j % r] = int(c)
    return ctx(vec)


def norm_by_doubling(poly, generator, h, r, ctx):
    """在循环卷积环内对连续共轭作二进制倍增，避免摊开 h 个全宽副本。"""
    v, length = ctx([1]), 0
    for bit in bin(h)[2:]:
        v = fold(v, act(v, pow(generator, length, r), r, ctx), r)
        length *= 2
        if bit == "1":
            v = fold(v, act(poly, pow(generator, length, r), r, ctx), r)
            length += 1
    return v


def invert_poly(a, f, n, ctx):
    # 仅当除式首项为单位才调用多项式除法，合数上遇到非单位直接拒绝。
    u, v = ctx([]), ctx([1])
    x, y = f, a
    while y:
        check(gcd(int(y[y.degree()]), n) == 1, "非单位主元")
        q, z = divmod(x, y)
        x, y, u, v = y, z, v, u - q * v
    check(x.degree() == 0, "导数不可逆")
    return (u * pow(int(x[0]), -1, n)) % f


class PeriodTrace:
    """只测试从高斯周期整基到幂基的转换，参数 r 为已筛得的素数。"""

    def __init__(self, n, r, h):
        check(n > 1 and gcd(n, r) == 1 and h > 0 and h % 2 and (r - 1) % (2 * h) == 0,
              "子域参数不合格")
        D = (r - 1) // h
        self.n, self.r, self.h, self.D = n, r, h, D
        ctx = self.ctx = fmpz_mod_poly_ctx(n)
        H = {i for i in range(1, r) if pow(i, h, r) == 1}
        self.gen = next(g for g in sorted(H) if len({pow(g, j, r) for j in range(h)}) == h)
        seen, reps = set(), []
        for i in range(1, r):
            if i not in seen:
                reps.append(i)
                seen.update(a * i % r for a in H)
        self.reps = reps
        self.phi = ctx([1] * r)
        eta = fmpz_poly([int(i in H) for i in range(r)])
        self.eta = ctx(eta.coeffs())
        power, self.cols = fmpz_poly([1]), []
        for i in range(D + 1):
            self.cols.append([(int(power[j]) - int(power[0])) % n for j in reps])
            if i < D:
                power = fold(power, eta, r)
        traces = [-sum(col) % n for col in self.cols]
        coeff = [1]
        for i in range(1, D + 1):
            check(gcd(i, n) == 1, "牛顿恒等式分母不可逆")
            s = sum(coeff[j] * traces[i - j] for j in range(i))
            coeff.append(-s * pow(i, -1, n) % n)
        self.f = ctx(coeff[::-1])
        check(not any(self.evaluate(self.f)), "周期多项式不消去")
        self.dual = invert_poly(self.f.derivative(), self.f, n, ctx)
        check((self.dual * self.f.derivative()) % self.f == ctx([1]), "导数逆有误")

    def evaluate(self, f):
        coeff = [int(x) for x in f.coeffs()]
        check(len(coeff) <= len(self.cols), "回代次数越界")
        return [sum(x * col[j] for x, col in zip(coeff, self.cols)) % self.n
                for j in range(self.D)]

    def convert(self, raw):
        n, r, D = self.n, self.r, self.D
        neg = [(int(raw[r-j]) - int(raw[0])) % n for j in self.reps]
        # 迹配对矩阵为 r 倍共轭置换减 h 倍全一矩阵。
        total = self.h * sum(neg)
        forms = [(r * x - total) % n for x in neg]
        moments = [sum(a * b for a, b in zip(forms, col)) % n for col in self.cols[:D]]
        numer = (self.f * self.ctx(moments[::-1])).right_shift(D)
        result = (numer * self.dual) % self.f
        target = [(int(raw[j]) - int(raw[0])) % n for j in self.reps]
        check(self.evaluate(result) == target, "换基未能回代")
        return result


def audit_projection():
    """逐项验证小导子的投影阶，并将有符号卷积行列式与多项式结果式对照。"""
    fields = even_fields = projections = 0
    for r in primes(199):
        if r == 2:
            continue
        g = next(a for a in range(2, r) if len({pow(a, i, r) for i in range(r-1)}) == r-1)
        for h in range(1, r, 2):
            if (r - 1) % h:
                continue
            m = (r - 1) // (2*h)
            weights = [sum(1 if 2 * pow(g, i + 2*m*j, r) < r else -1
                           for j in range(h)) for i in range(2*m)]
            check(weights[m:] == [-x for x in weights[:m]], "相反陪集不反号")
            # 下标越过半圈必须反号，普通循环矩阵在半次数为偶时会失去这一点。
            mat = fmpz_mat([[weights[(i-j) % (2*m)] for j in range(m)] for i in range(m)])
            det = abs(int(mat.det()))
            modulus = fmpz_poly([1] + [0]*(m-1) + [1])
            resultant = int(modulus.resultant(fmpz_poly(weights[:m])))
            check(0 < det == abs(resultant) <= r**m, "符号作用的核界异常")
            fields += 1
            even_fields += int(m % 2 == 0)
            odd = m // (m & -m)
            if odd == 1 or gcd(odd, h) != 1:
                continue
            for n in range(1, r):
                if any(pow(n, (r-1)//l, r) == 1 for l in primes(odd) if odd % l == 0):
                    continue
                d = next(i for i in range(1, m+1) if pow(n, h*i, r) in (1, r-1))
                check(d % odd == 0, "投影丢失奇阶")
                projections += 1
    check(even_fields and projections, "投影对照为空")
    print("符号矩阵", fields, "其中半次数为偶", even_fields, "保阶投影", projections)


def audit():
    # 不从协作者的在研文件导入算法。用逐项计数、逐项共轭和全环幂分别复核。
    pairs = norms = prime_tests = composite_tests = rejected = even_half = 0
    for r in (3, 5, 7, 11, 13, 19, 23, 31, 43, 67, 127, 271):
        for p in [p for p in primes(30000) if p % r == 1][:18]:
            check(jacobi_blocks(p, r) == symbol(p, r, r), f"计数不符 {p} {r}")
            pairs += 1
    print("系数对照", pairs)
    for r, h in ((7, 1), (19, 3), (31, 5), (43, 7), (67, 11), (271, 3),
                 (13, 3), (29, 7), (61, 5), (97, 3), (193, 3)):
        for n in (65537, (1 << 127) - 1, 37 * 73 * 109, 101**2, 101 * 103, 15):
            try:
                ring = PeriodTrace(n, r, h)
            except ValueError as err:
                if n in (65537, (1 << 127) - 1) or str(err) not in (
                        "非单位主元", "牛顿恒等式分母不可逆", "导数不可逆"):
                    raise
                rejected += 1
                continue
            ctx = ring.ctx
            for p in [p for p in primes(30000) if p % r == 1 and n % p][:3]:
                raw = ctx(jacobi_blocks(p, r)[1])
                v = norm_by_doubling(raw, ring.gen, h, r, ctx)
                ref = ctx([1])
                for a in range(1, r):
                    if pow(a, h, r) == 1:
                        ref = (ref * act(raw, a, r, ctx)) % ring.phi
                check(v % ring.phi == ref, "范数不符")
                norms += 1
                even_half += int(ring.D % 4 == 0)
                lhs = ring.convert(v).pow_mod(n, ring.f)
                rhs = ring.convert(act(v, n % r, r, ctx))
                full = ref.pow_mod(n, ring.phi)
                check(lhs.compose_mod(ring.eta, ring.phi) == full, "全环幂不符")
                check((lhs == rhs) == (full == act(ref, n % r, r, ctx) % ring.phi),
                      "顶验不符")
                if n in (65537, (1 << 127) - 1):
                    check(lhs == rhs, "素数顶验失败")
                    prime_tests += 1
                else:
                    composite_tests += 1
    check(min(pairs, norms, prime_tests, composite_tests, rejected, even_half) > 0, "对照组为空")
    print("范数", norms, "素数顶验", prime_tests, "合数对照", composite_tests,
          "合数换基提前拒绝", rejected, "其中半次数为偶的范数", even_half)


def audit_period_sample():
    """沿用统一制证组的 131 位正例，只替换并复核大因子段的运算。"""
    n = 1361129467683753853853498429727073175131
    r, h = 271, 3
    ring = PeriodTrace(n, r, h)
    ctx = ring.ctx
    ps = [p for p in primes(260000) if p % r == 1][:83]
    check(len(ps) == 83, "辅助素数不足")
    for p in ps:
        w, counts = jacobi_blocks(p, r)
        check((w, counts) == symbol(p, r, r), f"大样例系数不符 {p}")
        v = norm_by_doubling(ctx(counts), ring.gen, h, r, ctx)
        lhs = ring.convert(v).pow_mod(n, ring.f)
        rhs = ring.convert(act(v, n % r, r, ctx))
        check(lhs == rhs, f"子域顶验失败 {p}")
        check(lhs.compose_mod(ring.eta, ring.phi) == (v % ring.phi).pow_mod(n, ring.phi),
              f"大样例全环回代失败 {p}")
    print("131 位分支", len(ps), "次顶验，最大辅助素数", ps[-1])


if __name__ == "__main__":
    audit_projection()
    audit()
    audit_period_sample()
