"""第二十八轮。固定三次图上的射影缩放、单标量抽样、进位终检与计费。"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, prod, isqrt
from random import Random

import lucas_direct as old
from lucas_direct import H, W, N, P, Meter, ref, factor, GATE, DIVIDE

POS = ((1, 0), (0, 1), (-1, -1))
UNITS = POS+tuple((-x, -y) for x, y in POS)
SMALL = tuple(p for p in range(3, 252) if ref.prime_small(p))
ROUGH = (7*13,)+P[2:]


def norm(a, b):
    return a*a-a*b+b*b


@lru_cache(None)
def digits(a, b):
    # 0 至 2 表示三个正单位，3 至 5 表示三个负单位，-1 表示零。
    if not (a or b):
        return ()
    ds = []
    while (a, b) not in UNITS:
        j = (-1, 1, 0, 2)[2*(a % 2)+b % 2]
        x, y = (0, 0) if j < 0 else POS[j]
        u, v = (a-x)//2, (b-y)//2
        assert 2*u+x == a and 2*v+y == b and norm(u, v) < norm(a, b)
        ds.append(j)
        a, b = u, v
    return (UNITS.index((a, b)),)+tuple(reversed(ds))


def division(group):
    a, b = factor(group)
    m = prod(group)
    out = []
    for v, end in ((a+b, b), (b, -a)):
        q = r = 0
        for bit in format(N, f"0{W}b"):
            i, r = divmod(2*r, m)
            j, r = divmod(r+v*int(bit), m)
            q = 2*q+i+j
        assert (r+end) % m == 0
        out.append(q+(r+end)//m)
    assert tuple(out) == ref.divide(N, -1, a, b)
    return tuple(out)


def scaled(x, y):
    i = next((i for i, a in enumerate(y) if gcd(a, N) == 1), None)
    if i is None:
        return not any(x) and not any(y)
    return gcd(x[i], N) == 1 and all((a*y[i]-b*x[i]) % N == 0 for a, b in zip(x, y))


@lru_cache(None)
def terminal(group):
    # 固定因子图，三路余数和两个小因子排除余数可以同步计算。
    if group == ROUGH:
        # 块 91 只证非平凡。实际阶含 7 或 13，覆盖两种可能，不要求二者兼得。
        alternatives = [terminal((q,)+P[2:]) for q in P[:2]]
        return sum(v[0] for v in alternatives), tuple(v[1] for v in alternatives)
    if group == P:
        assert old.gate(N)
        return GATE, ()
    f = prod(group)
    z = f*f
    a, b = factor(group)
    r = a*pow(b, -1, f) % f
    v = pow(r, -1, z)
    assert N % f == r and (r*r+r+1) % f == 0 and gcd(N, 78) == 1
    assert N % r and N % (r*r % f)
    rows = []
    total = GATE
    for u, w, s in ((a, b, (a+b*N) % z), (1, 1, (2*v-r*r+(2*r-v*v)*N) % z)):
        limit = max(u, w)*((1 << H)+f*f)//f**3
        count = limit//2+1
        parity = (u+w-s) % 2
        if count > 200000:
            return None
        # 每批 W 位，一个存活掩码。整批共用本层小素数的余数读取。
        alive = list(range(count))
        depth = 0
        for p in SMALL:
            squares = {i*i % p for i in range(p)}
            t, h, l = (s+parity*z) % p, 2*z % p, 4*u*w*N % p
            alive = [k for k in alive if ((t+h*k)**2-l) % p in squares]
            depth += 1
            if not alive:
                break
        if alive:
            return None
        # 取固定的素数前缀。每批扫描一道初始化、每素数一趟、最后一趟非空检查。
        total += ((count+W-1)//W)*(depth+2)
        rows.append((count, depth))
    return total, tuple(rows)


class Fast(Meter):
    def __init__(self, version, group=P):
        super().__init__()
        self.version = version
        self.group = group
        self.extra = terminal(group)[0]
        self.bits_per = H if version >= 3 else 3*H
        self.info = {}

    def four(self, x):
        return self.twice(self.twice(x))

    def triple(self, x):
        return self.add(x, self.twice(x))

    def square4(self, u):
        a, b, c = u
        add, sub, m, dbl = self.add, self.sub, self.times, self.twice
        c2 = dbl(c)
        z = add(a, dbl(c2))
        p = m(c, c)
        q = m(b, z)
        if self.version < 5:
            r = m(a, sub(dbl(a), b))
            t = add(b, c2)
        else:
            t = add(b, c2)
            r = m(add(a, c2), sub(a, t))
        s = m(add(z, b), t)
        p2 = dbl(p)
        p3 = add(p2, p)
        if self.version >= 5:
            p5 = add(p3, p2)
            return add(add(r, q), p5), add(dbl(q), p5), sub(sub(s, q), p3)
        return add(add(r, q), p2), add(self.four(add(q, p2)), p2), dbl(sub(sub(s, q), p3))

    def product5(self, u, v):
        add, sub, m, dbl = self.add, self.sub, self.times, self.twice

        def values(point):
            a, b, c = point
            j = add(a, c)
            return add(j, b), sub(j, b), add(a, dbl(add(b, dbl(c))))

        base, last = m(u[0], v[0]), m(u[2], v[2])
        pos, neg, two = (m(i, j) for i, j in zip(values(u), values(v)))
        s = sub(add(pos, neg), dbl(add(base, last)))
        d = sub(pos, neg)
        h = self.four(last)
        g = sub(sub(sub(sub(two, base), self.four(h)), dbl(s)), d)
        tail = dbl(self.triple(last))
        low = dbl(self.triple(base))
        j = add(g, tail)
        # 6c1+4g+5尾项 = 3(D+G)+5尾项。共享五倍尾项。
        t = add(self.four(tail), tail)
        return add(low, j), add(self.triple(add(d, g)), t), add(add(self.triple(s), g), t)

    def mul(self, u, v):
        sq = u == v
        if self.version < (1 if sq else 2):
            return super().mul(u, v)
        self.ring["sq" if sq else "mul"] += 1
        y = self.square4(u) if sq else self.product5(u, v)
        scale = (1 if self.version >= 5 else 2) if sq else 6
        assert self.raw(y) == tuple(scale*i % N for i in ref.mul(self.raw(u), self.raw(v)))
        return y

    def sparse(self, u, seed, j):
        # 在原坐标直接加上线性变换，无须来回求共轭。
        a, b, d = u
        add, sub, dbl = self.add, self.sub, self.twice
        if j == 0:
            t = d, add(a, self.four(d)), add(b, d)
        elif j == 1:
            t = sub(self.triple(a), b), sub(sub(a, b), d), sub(0, add(a, d))
        else:
            t = sub(sub(b, dbl(a)), d), sub(dbl(sub(b, a)), self.triple(d)), add(sub(a, b), d)
        v = tuple(add(self.times(i, seed[0]), k) for i, k in zip(u, t))
        self.ring["sparse"] += 1
        y = self.raw(seed)
        for _ in range(j):
            y = ref.sig(y)
        assert self.raw(v) == ref.mul(self.raw(u), y)
        return v

    def chain(self, seed, data, thin=False):
        basis = [seed]

        def get(i):
            while len(basis) <= i:
                basis.append(self.sig(basis[-1]))
            return basis[i]

        def multiply(x, i):
            return self.sparse(x, seed, i) if thin else self.mul(x, get(i))

        j = data[0]
        x = get(j) if j < 3 else multiply(get((j+1) % 3), (j+2) % 3)
        for j in data[1:]:
            x = self.mul(x, x)
            if j >= 0:
                x = multiply(x, j)
        return x

    def beta(self, seed):
        a, b = division(self.group)
        self.extra += W
        if self.version >= 4:
            ds = digits(a, b)
            self.info = dict(first=ds[0], depth=len(ds)-1, nonzero=sum(i >= 0 for i in ds[1:]))
            x = self.chain(seed, ds, True)
        else:
            v = self.sig(seed)
            bank = {(1, 0): seed, (0, 1): v, (1, 1): self.mul(seed, v)}
            bits = [(a >> i & 1, b >> i & 1) for i in reversed(range(max(a, b).bit_length()))]
            self.info = dict(first=bits[0], depth=len(bits)-1, nonzero=sum(map(any, bits[1:])))
            x = bank[bits[0]]
            for key in bits[1:]:
                x = self.mul(x, x)
                if any(key):
                    x = self.mul(x, bank[key])
        assert scaled(self.raw(x), ref.act(self.raw(seed), a, b))
        return x

    def children(self, u, group, need):
        if len(group) == 1:
            yield group[0], u
            return
        k = cut(self.version, group)[1]
        a, b = group[:k], group[k:]
        for side, rest in ((a, b), (b, a)):
            if need.intersection(side):
                data = link(self.version, rest)[1]
                y = self.chain(u, data) if data else self.joint(u, rest)[0]
                yield from self.children(y, side, need)

    def collect(self, coin, ready):
        self.coins += self.bits_per
        point = self.load(coin) if self.version < 3 else (self.op("read", data=coin), 1, 0)
        x = self.beta(point)
        for q, u in self.children(x, self.group, set(self.group)-ready.keys()):
            if self.scan(u[1]) | self.scan(u[2]):
                ready[q] = u
        return tuple(q for q in self.group if q not in ready)

    def ledger(self, gen, width):
        last = {k: i for i, (_, args) in enumerate(self.ops, 2) for k in args}
        live = {0, 1}
        peak = 2
        for i, (op, args) in enumerate(self.ops, 2):
            assert set(args) <= live
            if op not in ("test", "ne"):
                live.add(i)
            peak = max(peak, len(live))
            for j in set(args+(i,)):
                if j > 1 and last.get(j, i) == i:
                    live.discard(j)
        cnt = Counter(k for k, _ in self.ops)
        sq = sum(k == "*" and i[0] == i[1] for k, i in self.ops)
        trips = len(self.ops)+self.extra+2*W*cnt["*"]
        z = self.bits if gen else W*cnt["read"]
        work = money(width, trips, self.coins, z, gen)
        assert peak+10 <= width and width >= 26, (peak, width)
        return dict(rs=self.ring["sq"], rm=self.ring["mul"]+self.ring["sparse"],
                    thin=self.ring["sparse"], bs=sq, bm=cnt["*"]-sq, lin=cnt["+"]+cnt["-"],
                    sig=self.ring["sig"], coins=self.coins, bits=z, peak=peak, width=width,
                    trips=trips, stack=work-W-self.coins-z-(1 if gen else 2), ticks=work)

    def replay(self, width):
        # 每槽对应 W 位纵列。按最后引用复用空槽，不移动其他列。
        # 整数位运算打包一列，和逐行弹压内核分开核查。
        last = {k: i for i, (_, args) in enumerate(self.ops, 2) for k in args}
        reg = [0, 1]+[0]*(width-2)
        free = list(range(width-11, 1, -1))
        pos = {0: 0, 1: 1}
        passes = self.extra
        for j, (op, args) in enumerate(self.ops, 2):
            passes += 1
            if op == "read":
                out = self.val[j]
            else:
                x, y = (reg[pos[i]] for i in args)
                if op == "*":
                    out = 0
                    for k in reversed(range(W)):
                        out += out
                        if out >= N:
                            out -= N
                        out += x*((y >> k) & 1)
                        if out >= N:
                            out -= N
                    passes += 2*W
                elif op == "+":
                    out = x+y
                    if out >= N:
                        out -= N
                elif op == "-":
                    out = x-y
                    if out < 0:
                        out += N
                else:
                    assert (x == y) == (op == "test")
                    out = None
            if out is not None:
                assert out == self.val[j] and free
                pos[j] = free.pop()
                reg[pos[j]] = out
            for k in set(args+(j,)):
                if k > 1 and k in pos and last.get(k, j) == j:
                    free.append(pos.pop(k))
        return passes


def money(width, trips, coins=0, z=0, gen=True):
    return W+((width+1)*W+1)*(3+4*trips)+coins+z+(1 if gen else 2)


@lru_cache(None)
def link(ver, group):
    # 用同一个实际算术内核计量一条固定树边。首投影和叶路由另计。
    c = Fast(ver)
    point = c.load((7, 2, 3))
    c.joint(point, group)
    opts = [(c.ledger(False, 96)["trips"]-GATE-3, ())]
    if ver >= 5:
        a, b = factor(group)
        for sign in (1, -1):
            x, y = a*sign, -b*sign
            for _ in range(3):
                d = digits(x, y)
                c = Fast(ver)
                c.chain(c.load((7, 2, 3)), d)
                opts.append((c.ledger(False, 96)["trips"]-GATE-3, d))
                x, y = -y, x-y
    return min(opts)


@lru_cache(None)
def cut(ver, group):
    if len(group) == 1:
        return 0, 0
    if ver < 5:
        k = old.plan(group)[1]
        ks = (k,)
    else:
        ks = range(1, len(group))
    return min((sum(link(ver, g)[0]+cut(ver, g)[0] for g in (group[:i], group[i:])), i)
               for i in ks)


def branch(ver, group, missing):
    if len(group) == 1:
        return 2
    i = cut(ver, group)[1]
    a, b = group[:i], group[i:]
    return sum(link(ver, rest)[0]+branch(ver, side, missing)
               for side, rest in ((a, b), (b, a)) if missing.intersection(side))


def start(ver, group):
    g = Fast(ver, group)
    g.extra += DIVIDE+(3*W+2 if ver >= 4 else 0)
    return g


def sample(ver, group, seeds, widths=(96, 96), replay=False):
    g, v = start(ver, group), Fast(ver, group)
    points = {}
    for seed in seeds:
        missing = g.collect(seed, points)
        if not missing:
            break
    if missing:
        return missing, g.ledger(True, widths[0]), None
    ag = av = None
    for q in group:
        u = points[q]
        ag = g.combine(ag, g.check(u, (q,), False))
        g.send(u)
        av = v.combine(av, v.check(v.load(g.raw(u)), (q,), False))
    g.end(ag)
    v.end(av)
    gen, verify = g.ledger(True, widths[0]), v.ledger(False, widths[1])
    if replay:
        assert g.replay(widths[0]) == gen["trips"]
        assert v.replay(widths[1]) == verify["trips"]
    return g.info, gen, verify


def clock_parts(ver, group):
    g = start(ver, group)
    seed = (0, 1, 0) if ver < 3 else 0
    g.collect(seed, {})
    total = g.ledger(True, 96)["trips"]
    edge = cut(ver, group)[0]
    base = total-edge-2*len(group)-g.extra+W
    assert total == g.extra-W+base+branch(ver, group, set(group))
    return total, base, edge


@lru_cache(None)
def find_seeds(ver, group):
    # 复现第一个全齐带，样例选择不参与概率计算。
    r = Random(270013)
    trial = 0
    good = partial = None
    while good is None or partial is None:
        trial += 1
        val = old.draw(r) if ver < 3 else r.getrandbits(H)
        if (ver < 3 and (not any(val) or max(val) >= N)) or (ver >= 3 and val >= N):
            continue
        missing = start(ver, group).collect(val, {})
        if not missing and good is None:
            good = (trial, val)
        if missing and partial is None:
            partial = (trial, val, missing)
        assert trial < 128
    return good, partial


def probability(ver, group, width, gen, show=False):
    trips, beta, projection = clock_parts(ver, group)
    cost = start(ver, group)
    first = cost.extra
    coins = cost.bits_per
    read = coins//H
    invalid = money(width, first+read, coins)
    second_bad = money(width, trips+read, 2*coins)
    q = prod(group)
    rho = Fraction(N, 1 << H) if ver >= 3 else Fraction(N**3-1, 1 << (3*H))
    p1 = Fraction(prod(p-1 for p in group), q)
    p2 = Fraction(prod(p*p-1 for p in group), q*q)
    success = rho*(p1+rho*(p2-p1))
    # 在独立均匀参照分布下，每条边付费只取决于其子树是否与缺集相交。
    def expected(g):
        if len(g) == 1:
            return Fraction(2, g[0])
        idx = cut(ver, g)[1]
        a, b = g[:idx], g[idx:]
        return sum(expected(side)+link(ver, rest)[0]*(1-Fraction(
            prod(p-1 for p in side), prod(side))) for side, rest in ((a, b), (b, a)))

    init = money(width, trips, coins)
    tail = gen["ticks"]-init
    rate = 4*((width+1)*W+1)
    extra = rho*rho*((1-p1)*(coins+rate*beta)+rate*expected(group))
    avg = (1-rho)*invalid+rho*init+success*tail+extra+rho*(1-p1)*(1-rho)*(second_bad-init)
    full = beta+projection+2*len(group)
    cap = gen["ticks"]+coins+rate*full
    eps = Fraction(isqrt(N)+2, N) if ver >= 3 else Fraction(0)
    tv = min(Fraction(1), (3**len(group)-1)*eps/2)
    # 缺集分布与两个独立抽样给出统一的区间，无须把直线种子当成独立 CRT。
    dist = 2*tv
    assert success > dist
    result = dict(valid=float(rho), p1=float(p1), p2=float(p2), error1=float((2**len(group)-1)*eps),
                  error2=float(2*(2**len(group)-1)*eps), tv=float(tv), ok=float(success),
                  invalid=invalid, second_bad=second_bad, failcap=cap-tail, cap=cap,
                  mean=float(avg), normalized=float(avg/success),
                  mean_err=float(dist*cap),
                  norm_err=float(dist*(cap+avg/success)/(success-dist)))
    if show:
        print("billing", "beta", beta, "projection", projection, "initial", init,
              "whole", result)
    return result


def choose():
    # 候选允许提前终止，只留仍需参与两类进位终检的精确分量。
    opts = []
    for cnt in (0, 1, 2):
        for omit in combinations(P, cnt):
            group = tuple(q for q in P if q not in omit)
            if not terminal(group):
                continue
            ver = 6
            seed = find_seeds(ver, group)[0][1]
            _, g, v = sample(ver, group, [seed], (88, 40))
            pay = probability(ver, group, 88, g)
            score = pay["normalized"]+v["ticks"]
            opts.append((score, omit, terminal(group), group))
    print("feasible", len(opts), "front", [r[:3] for r in sorted(opts)[:5]])
    return min(opts)[-1]


def main():
    assert N % 2 and N % 3 and gcd(N, 13) == 1
    for ver in range(8):
        group = P if ver < 6 else (choose() if ver == 6 else ROUGH)
        widths = (96, 96) if ver < 5 else (88, 40)
        good, partial = find_seeds(ver, group)
        info, g, v = sample(ver, group, [good[1]], widths, True)
        print("G", ver, "target", group, "draw", good, "digits", info, "terminal", terminal(group))
        print("gen", g, "ver", v, "joint", g["ticks"]+v["ticks"])
        if ver >= 5:
            print("same96", sample(ver, group, [good[1]])[1:])
        data = probability(ver, group, widths[0], g, True)
        fix = sample(ver, group, [partial[1], good[1]], widths, True)[1]
        assert fix["ticks"] <= data["cap"]
        print("fix", partial[0], partial[2], fix["ticks"])
        if ver < 3:
            full = sample(ver, group, [(1, 0, 0), good[1]], widths)[1]
            assert full["ticks"] == data["cap"]
        print("peaklink", peaklink(ver, group))


def peaklink(ver, group):
    if len(group) == 1:
        return 0
    k = cut(ver, group)[1]
    used = []
    for side in (group[:k], group[k:]):
        c = Fast(ver)
        u = c.load((7, 2, 3))
        data = link(ver, side)[1]
        x = c.chain(u, data) if data else c.joint(u, side)[0]
        c.send(u+x)
        used.extend([c.ledger(False, 96)["peak"], peaklink(ver, side)])
    return max(used)


if __name__ == "__main__":
    main()
