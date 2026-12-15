"""检查真实导子、截断参数和合数，所有实验均注明覆盖层次。"""
from collections import Counter
from math import gcd, prod
from itertools import combinations
from race_slots import (windows, project, gates, root_up, ceil, factors, labels, Window,
                        TracePeriod, PeriodTrace, Reject, require, unit_grid, verify,
                        attempt, progression, trace_vector, act, jacobi_blocks, norm_by_doubling)
from race_jac import primes
from race_split import signed_order


def rejected(f, *args):
    try:
        f(*args)
    except (Reject, ValueError):
        return
    raise AssertionError("未拒绝")


def proth(row, size):
    """给出带二幂证明的素数，二部严格大于平方根。"""
    scale = 1 << ((row.high.bit_length()+1)//2)
    out = []
    lo = row.low if row.count == 2 else 6*row.low//5
    for k in range(ceil(lo-1, scale) | 1, (row.high-1)//scale+1, 2):
        p = 1+k*scale
        if any(p % l == 0 for l in (3, 5, 7, 11, 13, 17, 19)):
            continue
        a = next((a for a in range(2, 18) if pow(a, (p-1)//2, p) == p-1), None)
        if a:
            require(scale**2 > p)
            out.append((p, a))
            if len(out) == size:
                break
    return out


def actual():
    bits = 2**160
    for row in windows(bits, 0):
        table = proth(row, 48)
        # 将二部固定为二，整除标签有严格素性证明。
        for group in combinations(table, row.count):
            ls = [p for p, a in group]
            r = 1+2*prod(ls)
            if not row.y <= 2*r <= 2*row.y or pow(2, r-1, r) != 1:
                continue
            a = next((a for a in range(2, 40) if pow(a, r-1, r) == 1 and
                      all(gcd(pow(a, (r-1)//l, r)-1, r) == 1 for l in [2]+ls)), None)
            if a is None:
                continue
            # 只按模 r 读取虚拟输入 2^(b−1)+1，不构造整个输入。
            x = (pow(2, bits-1, r)+1) % r
            h, m, d = project(x, r, 2, ls)
            require(m == d and d in ls)
            print('导子单独通过计数门', gates(bits, row, r, m, d))
            print("真实导子", row.count, r, "原根", a, "标签及见证", group, "投影", d)
            break
        else:
            raise AssertionError("区间内没有二部为二的实例")


def sizes():
    for t, level in [(160, 0), (512, 0), (8192, 0), (4096, 4), (4096, 8)]:
        bits = 2**t
        rows = list(windows(bits, level))
        ok = 0
        for i, row in enumerate(rows):
            require(not i or rows[i-1].stop == row.start)
            require(row.y//row.low**row.count <= row.rest)
            require(row.high**row.count < row.y and row.y > bits*row.rest**2)
            ok += int(gates(bits, row, row.y, row.low, row.low))
        require(rows[-1].stop == ceil(bits, 2))
        print("名义位长 2^", t, "层数参数", level, "保守门通过", ok, "/", len(rows))


def envelope():
    # 对所有内档用两个分别单调的比值，避免把最小 s 和最大 L 合并。
    for t, level in [(16384, 4), (65536, 8)]:
        b = 2**t
        rows = list(windows(b, level))
        for row in rows:
            width = row.x.bit_length()
            require(row.start*row.low > 128*width*width*b)
            require(row.p**2*row.low > 32*row.stop*b)
            require(min(row.p, row.start//(2*width)) > 2*(9*row.y.bit_length()+4))
        print("名义位长分项充分界", t, level, len(rows))


def orders():
    cnt = Counter()
    for r in primes(2000):
        if r < 3:
            continue
        ls = [p for p in factors(r-1) if p > 2 and (r-1) % (p*p)]
        if len(ls) < 2:
            continue
        two = (r-1) & -(r-1)
        row = Window(3, 6, r, r*r, 4, len(ls), 3, r, r)
        try:
            labels(row, r, 20)
        except Reject:
            require(any((r-1) % (p*p) == 0 for p in factors(r-1) if p > 2))
        M = (r-1)//prod(ls)
        g = next(a for a in range(2, r) if all(pow(a, (r-1)//l, r) != 1 for l in factors(r-1)))
        x = 1
        for j in range(1, r):
            x = x*g % r
            e = (r-1)//gcd(j, r-1)
            if all(e % l for l in ls):
                require(M % e == 0 and pow(x, M, r) == 1)
                rejected(project, x, r, two, ls)
                cnt["缺失"] += 1
            else:
                h, m, d = project(x, r, two, ls)
                require(d == signed_order(pow(x, h, r), r)[0] and any(d % l == 0 for l in ls))
                cnt["保留"] += 1
                cnt["偶半次"] += int(m % 2 == 0)
                cnt["三标签"] += int(len(ls) >= 3)
    require(all(cnt[k] for k in ("缺失", "保留", "偶半次", "三标签")))
    rejected(labels, Window(3, 6, 127, 0, 1, 2, 3, 7, 20), 127, 20)
    rejected(labels, Window(3, 6, 193, 0, 1, 1, 3, 3, 64), 193, 2)
    print("阶对照", cnt)


def traces():
    total = Counter()
    for r in primes(75):
        for h in range(1, r, 2):
            if (r-1) % (2*h):
                continue
            for n in [65537, 101*103, 101**2, 1000003]:
                try:
                    K = TracePeriod(n, r, h)
                except (ValueError, Reject):
                    require(n not in (65537, 1000003))
                    total["非单位"] += 1
                    continue
                ref = PeriodTrace(n, r, h)
                require(K.f == ref.f)
                p = next(progression(12000, r))
                v = norm_by_doubling(K.ctx(jacobi_blocks(p, r)[1]), K.gen, h, r, K.ctx)
                require(trace_vector(v, r, h, n) == trace_vector(v+7*K.phi, r, h, n))
                require(K.convert(v) == ref.convert(v))
                expected = (v % K.phi).pow_mod(n, K.phi) == act(v, n % r, r, K.ctx) % K.phi
                require(K.top(p) == expected and (expected or n not in (65537, 1000003)))
                total["合数" if n in (101*103, 101**2) else "素数"] += 1
                total["全域末迹"] += int(h == 1)
                total["偶半次"] += int(K.D % 4 == 0)
    print("迹回代", total)


def negatives():
    for n, q in [(15, 3), (77, 7), (125, 5), (143, 11), (899, 29), (1105, 5),
                 (5459, 53), (294409, 37), (118901521, 271)]:
        require(n % q == 0)
        unit_grid(n, q)
        rejected(unit_grid, n, q+1)
        for mode in (True, False):
            require(not verify(n, "1", pair=mode) and attempt(n, pair=mode, draw=lambda _: 0) is None)
        print("网格首坏差", n, q)
    K = TracePeriod(118901521, 23, 11)
    ps = list(progression(30000, 23))
    require(len(ps) == 65 and all(K.top(p) for p in ps))
    print("真子域裸顶验误收", len(ps))
    K = TracePeriod(65537, 13, 3)
    rejected(K.convert, K.ctx.gen())
    K.dual = K.ctx([0])
    rejected(K.convert, K.ctx([1]))


if __name__ == "__main__":
    sizes()
    actual()
    envelope()
    orders()
    traces()
    negatives()
