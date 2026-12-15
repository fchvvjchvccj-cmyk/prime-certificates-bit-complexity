"""逐层复核，严格区分小样例、位长算术和有限入口。"""
from collections import Counter
from itertools import islice
from math import gcd
from unittest.mock import patch

import race_bands as b
from race_jac_blocks import PeriodTrace, act, fold, jacobi_blocks, norm_by_doubling
from race_period import rectangle


def check(value):
    if not value:
        raise AssertionError("对照失败")


def arithmetic():
    for exponent in (256, 384, 512, 1024):
        bits = 2**exponent
        w = (2*bits-1).bit_length()
        rows = list(b.bands(bits))
        short = sum(row.T**3 <= row.Y for row in rows)
        check(not short or exponent == 384)
        for i, row in enumerate(rows):
            j, d, y, x, t, p = row
            check(j == b.root_up(bits)*w**18*2**i and p == j)
            check(t >= d and bits*d*d*w**4 <= 4*y)
            D = max(y//t, 4*t)
            check(D*(2*y).bit_length() < bits and x > y*p*x.bit_length())
            # 以 d 取下界，r 取上界，按每份 m 计入两次取整损失。
            c = b.root_up(b.ceil(8*j*bits, d))
            check(j//(2*x.bit_length())-1 > 9*y.bit_length()+1+c)
            check(b.gate(bits, row, y, d, d))
        if rows:
            check(2*rows[-1].J < bits <= 4*rows[-1].J)
        print("位长参数 2^", exponent, "档数", len(rows), "三重去重界不足", short)
    check(not rectangle(5, 1, 6, 1))
    print("旧矩形反例拒绝")


def sieve():
    total = before = after = duplicate = 0
    for r in b.primes(401):
        if r == 2:
            continue
        for x in (5, 20, 201, 2000, 10000):
            check(list(b.progression(x, r)) ==
                  [p for p in b.primes(x) if 2*p >= x and p % r == 1])
            total += 1
        if r % 4 != 3:
            continue
        ts = [l for l in b.factors(r-1) if l > 2 and (r-1) % (l*l)]
        duplicate += int(len(ts) > 1)
        for t in ts:
            for a in range(1, r):
                u = b.signed_order(a, r)[0]
                h = t if u % t else (r-1)//(2*t)
                d = b.signed_order(pow(a, h, r), r)[0]
                check(d == u//gcd(u, h) == (u if u % t else t))
                before += int(u % t != 0)
                after += int(u % t == 0)
    check(min(before, after, duplicate) > 0)
    print("筛对照", total, "两种投影", before, after, "多标签导子", duplicate)


def columns():
    counts = Counter()
    for r in b.primes(99):
        for h in range(1, r, 2):
            if (r-1) % (2*h):
                continue
            reps, gen, mat = b.table(r, h)
            for n in (65537, 101*103, 101**2, 15):
                ctx = b.fmpz_mod_poly_ctx(n)
                eta = ctx([int(pow(i, h, r) == 1) for i in range(r)])
                a = ctx([1])
                for col in b.krylov(mat, n):
                    check(col == [(int(a[i])-int(a[0])) % n for i in reps])
                    a = fold(a, eta, r)
                    counts["列"] += 1
                if gcd(n, r) != 1:
                    continue
                try:
                    K = b.FastPeriod(n, r, h)
                except (b.Reject, ValueError):
                    check(n != 65537)
                    counts["拒绝"] += 1
                    continue
                ref = PeriodTrace(n, r, h)
                check(ref.cols == K.cols and K.gen == gen and K.f == ref.f)
                for p in islice(b.progression(10000, r), 2):
                    v = norm_by_doubling(ctx(jacobi_blocks(p, r)[1]), gen, h, r, ctx)
                    truth = (v % ref.phi).pow_mod(n, ref.phi) == act(v, n % r, r, ctx) % ref.phi
                    check(K.top(p) == truth and (truth or n != 65537))
                    counts["素数" if n == 65537 else "合数"] += 1
    check(all(counts[key] for key in ("列", "拒绝", "素数", "合数")))
    print("全环对照", counts)


def carmichael():
    n, r, h = 118901521, 23, 11
    qs = (271, 541, 811)
    check(n == qs[0]*qs[1]*qs[2] and all(q in b.primes(811) for q in qs))
    check(all((n-1) % (q-1) == 0 and pow(q, h, r) == 1 and q % r != 1 for q in qs))
    K = b.FastPeriod(n, r, h)
    ps = list(b.progression(30000, r))
    check(ps and all(K.top(p) for p in ps))
    check(b.signed_order(pow(n, h, r), r)[0] == 1)
    check(not b.gate(n.bit_length(), b.Band(8, 2, 32, 30000, 5, 8), r, 1, 1))
    print("真子域裸验误收", n, len(ps), "次，投影阶为一")


def finite():
    n = 1361129467683753853853498429727073175131
    row = b.plan(n, True)[2][0]
    check(not b.gate(131, row, 223, 37, 37))
    cost = Counter()
    words = iter([2*n, 0, 225, 223])
    cert = b._attempt(n, lambda _: next(words), True, cost)
    check(cert == b.field(0, 131)+b.field(2, 131)+b.field(223, 9))
    print("有限生成", len(cert), cost)
    cost = Counter()
    check(b._verify(n, cert, True, cost) and not b.verify(n, cert))
    print("有限独验", cost, "末素数", b.select(n, row, 223, True)[1][-1])
    for bad in (cert[:-9], cert+'1', cert[1:], 'x'+cert[1:], b.field(n, 131)+cert[131:],
                '0'*262+cert[-9:], cert[:-9]+b.field(225, 9), cert[:-9]+b.field(283, 9)):
        check(not b._verify(n, bad, True, Counter()))
    for composite in (5*((1 << 128)+1), 3*((1 << 129)+1), (2**65+1)**2):
        check(composite.bit_length() == 131 and not b._verify(composite, cert, True, Counter()))
    cost = Counter()
    check(b._attempt(n, lambda _: 0, True, cost) is None and cost["draws"] == 9**4)
    cost = Counter()
    real = b.FastPeriod.top

    def late(self, p):
        return real(self, p) and cost["tops"] < row.count

    with patch.object(b.FastPeriod, "top", late):
        check(not b._verify(n, cert, True, cost) and cost["tops"] == row.count)
    print("坏串、合数、抽样耗尽、末项注入失败均拒绝", cost)


if __name__ == "__main__":
    arithmetic()
    sieve()
    columns()
    carmichael()
    finite()
