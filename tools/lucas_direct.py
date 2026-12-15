"""第二十七轮。三次射影生成、共同素因子与同一物理帧计价。"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from random import Random

from lucas_cubic_share import (A, B, M, N, P, Circuit, action, chain, factor,
                               ref, target, tree)

H = N.bit_length()
W = H+1
F = 97*W+1
R = N % M
Z = M*M
PAIRS = tuple(combinations(range(3), 2))
SINGLE = tuple((q,) for q in P)


def gate(n):
    # 固定因子图的一条充分入口。两个判别式分别在模十一和三下排除。
    if n.bit_length() != H or not n % 2 or not n % 13:
        return False
    assert (A+B)*(1 << H) < M**3 and gcd(3*B, M) == 1
    assert R % 2 == (R*R % M) % 2 == 0 and (B*R-A) % M == 0
    assert (R*R+R+1) % M == 0 and all(ref.prime_small(p) for p in P)
    inv = pow(R, -1, Z)
    k = (2*R-inv*inv) % Z
    x = y = r = 0
    for bit in format(n, f"0{W}b"):
        r = (2*r+int(bit)) % M
        x = (2*x+B*int(bit)) % Z
        y = (2*y+k*int(bit)) % Z
    if r != R:
        return False
    x = (x+A) % Z
    y = (y+2*inv-R*R) % Z
    assert x == (A+B*n) % Z and y == (pow(n, -1, Z)+n*n) % Z
    return all(all((s*s-4*a*b*n-u*u) % p for u in range(p))
               for a, b, s, p in ((A, B, x, 11), (1, 1, y, 3)))


def divide_stream(n):
    # 模 M 的两路线性式。双倍、带位加、两次进位并入商。
    out = []
    for a, b in ((A+B, B), (B, -A)):
        q = r = 0
        for bit in format(n, f"0{W}b"):
            c, r = divmod(2*r, M)
            d, r = divmod(r+int(bit)*a, M)
            q = 2*q+c+d
            assert 0 <= q < n and 0 <= r < M
        carry, r = divmod(r+b, M)
        assert r == 0
        out.append(q+carry)
    assert tuple(out) == ref.divide(n, -1, A, B)
    return tuple(out)


def cost(sq, mul, sig, scalar, peak, passes, coins, payload, total):
    return dict(sq=sq, mul=mul, sig=sig, scalar=scalar, peak=peak, trips=passes,
                stack=3*F+4*F*passes, coins=coins, bits=payload, ticks=total)


def clock(trips, coins, payload, gen):
    # 构帧并反转，两端各自付账。制证停机或验证尾检与停机。
    return W+3*F+4*F*trips+coins+payload+(1 if gen else 2)


GATE = 1+3*W+2
DIVIDE = 4*W+2


class Meter(Circuit):
    def __init__(self):
        super().__init__()
        self.coins = self.bits = 0
        self.extra = GATE

    def scan(self, x):
        # 以一个引用标注单槽整趟扫描，确保寄存器活到读数结束。
        self.op("test", x, x)
        return self.val[x] != 0

    def send(self, point):
        for i in point:
            self.scan(i)
            self.bits += W

    def bill27(self, gen):
        last = {i: j for j, (_, args) in enumerate(self.ops, 2) for i in args}
        live = {0, 1}
        peak = 0
        for j, (op, args) in enumerate(self.ops, 2):
            assert set(args) <= live
            if op not in ("test", "ne"):
                live.add(j)
            peak = max(peak, len(live))
            for i in set(args+(j,)):
                if i > 1 and last.get(i, j) == j:
                    live.discard(i)
        # 含乘累加、模数、标志游标、共用的两路商余临时槽。
        assert max(peak+18, 26) <= 96, peak
        cnt = Counter(op for op, _ in self.ops)
        trips = len(self.ops)+self.extra+2*W*cnt["*"]
        payload = self.bits if gen else W*cnt["read"]
        assert not gen or self.coins == H*cnt["read"]
        return cost(self.ring["sq"], self.ring["mul"], self.ring["sig"], cnt["*"],
                    peak, trips, self.coins, payload, clock(trips, self.coins, payload, gen))

    def sample(self, triple):
        # 三次固定长度抽取，各一趟，同时检查范围和全零。
        self.coins += 3*H
        assert any(triple) and max(triple) < N
        return self.load(triple)

    def project(self, s):
        a, b = divide_stream(N)
        v = self.sig(s)
        bank = {(1, 0): s, (0, 1): v, (1, 1): self.mul(s, v)}
        x = None
        for i in reversed(range(W)):
            self.extra += 1
            key = (a >> i & 1, b >> i & 1)
            if x is not None:
                x = self.mul(x, x)
            if any(key):
                x = bank[key] if x is None else self.mul(x, bank[key])
        assert self.raw(x) == ref.act(self.raw(s), a, b)
        return x

    def to_unit(self, u):
        y = self.sig(u)
        z = self.sig(y)
        num = self.mul(self.mul(u, u), z)
        inv = self.inverse(self.mul(self.mul(u, y), z)[0])
        w = tuple(self.times(i, inv) for i in num)
        assert ref.mul(self.raw(w), self.raw(y)) == self.raw(u)
        return w

    def leaves(self, u, group, need):
        if not need.intersection(group):
            return
        if len(group) == 1:
            yield group[0], u
            return
        cut = plan(group)[1]
        l, r = group[:cut], group[cut:]
        for side, rest in ((l, r), (r, l)):
            if need.intersection(side):
                yield from self.leaves(self.joint(u, rest)[0], side, need)

    def fill(self, seed, points):
        x = self.project(self.sample(seed))
        for q, u in self.leaves(x, P, set(P)-points.keys()):
            if self.scan(u[1]) | self.scan(u[2]):
                points[q] = u
        return tuple(q for q in P if q not in points)

    def normal(self, u, mode, inv=None):
        # 验证器使用负载逆元。制证端自检时自行求逆并输出。
        self.op("test", self.norm(u), 1)
        acc = 1

        def record(l, r):
            nonlocal acc
            if mode == "C":
                # 对素域选第一个非零差，保留三次扫描以固定时钟。
                flags = [self.val[x] != self.val[y] for x, y in zip(l, r)]
                for i, (x, y) in enumerate(zip(l, r)):
                    self.op("ne" if flags[i] else "test", x, y)
                k = flags.index(True)
                d = self.sub(l[k], r[k])
            else:
                d = self.norm(tuple(self.sub(i, j) for i, j in zip(l, r)))
            acc = self.times(acc, d)

        def visit(x, group, top):
            _, cut, left = tree(group, top)
            if cut:
                l, r = group[:cut], group[cut:]
                visit(self.joint(x, r)[0], l, left)
                visit(self.joint(x, l)[0], r, top and not left)
                return
            powers = self.bank(x, target(group, top)) if top or len(group) > 1 else {}
            if top:
                a, b = factor(group)
                self.eq(powers[a], self.sig(powers[b]))
            if len(group) == 1:
                record(x, (1, 0, 0))
            else:
                for q in group:
                    a, b = factor((q,))
                    record(powers[a], self.sig(powers[b]))

        if mode == "A":
            self.eq(self.power(u, A), self.sig(self.power(u, B)))
            for q in P:
                a, b = factor(tuple(p for p in P if p != q))
                record(self.power(u, a), self.sig(self.power(u, b)))
        else:
            visit(u, P, True)
        if mode == "C":
            self.op("ne", acc, 0)
            return ()
        if inv is None:
            return (self.inverse(acc),)
        val = self.op("read", data=inv)
        self.op("test", self.times(acc, val), 1)
        return (val,)

    def check(self, u, group, normalized):
        powers = {1: u}
        for i, j in links(group):
            powers[i+j] = self.mul(powers[i], powers[j])

        def pair(g):
            a, b = factor(g)
            return powers[a], self.sig(powers[b])

        x, y = pair(group)
        if normalized:
            for i, j in PAIRS:
                self.op("test", self.times(x[i], y[j]), self.times(x[j], y[i]))
            return []
        flags = [self.scan(x[i]) for i in (1, 2)]
        i = flags.index(True)+1
        for j in range(3):
            if j != i:
                self.op("test", self.times(x[i], y[j]), self.times(x[j], y[i]))
        witnesses = [x[i]]
        if len(group) > 1:
            for q in group:
                l, r = pair(tuple(p for p in group if p != q))
                ds = [self.sub(self.times(l[j], r[k]), self.times(l[k], r[j]))
                      for j, k in PAIRS]
                witnesses.append(ds[[self.scan(d) for d in ds].index(True)])
        return witnesses

    def combine(self, acc, terms):
        for t in terms:
            acc = t if acc is None else self.times(acc, t)
        return acc

    def end(self, acc):
        if acc is not None:
            for _ in range((H-1).bit_length()):
                acc = self.times(acc, acc)
            self.op("ne", acc, 0)


@lru_cache(None)
def plan(group):
    # 连续区间二分，按实际环乘与线性共轭的往返数优化。
    if len(group) == 1:
        return 0, 0
    return min((edge(group[:k])+edge(group[k:])+plan(group[:k])[0]+plan(group[k:])[0], k)
               for k in range(1, len(group)))


def edge(group):
    count, turn, digits = action(group)
    sq = len(digits)-1
    return sq*(6*(2*W+1)+14)+(count-sq)*(9*(2*W+1)+14)+turn*11


@lru_cache(None)
def links(group):
    # 小链精确搜索，较大指数比较二进制递归以及逐项补和两种图。
    todo = sorted({v for g in (group,)+tuple(tuple(p for p in group if p != q)
                  for q in group if len(group) > 1) for v in factor(g)})
    if max(todo) <= 12:
        return chain(tuple(todo))
    choices = []
    for greedy in (True, False):
        known = {1}
        pairs = []

        def insert(x):
            if x in known:
                return
            if greedy and any(x-y in known for y in known):
                a = max(y for y in known if x-y in known)
                b = x-a
            else:
                a, b = x//2, x-x//2
            insert(a)
            insert(b)
            pairs.append((a, b))
            known.add(x)

        for t in todo:
            insert(t)
        choices.append((sum((6 if i == j else 9)*(2*W+1)+14 for i, j in pairs), pairs))
    return min(choices)[1]


def fold(c, us):
    x, *rest = us
    for v in rest:
        x = c.mul(x, v)
    return x


def partition():
    # 全部相邻单块、双块、三块。含制证自检、读写及子点合成，固定占帧。
    @lru_cache(None)
    def piece(g):
        share = links(g)
        scan = sum((6 if a == b else 9)*(2*W+1)+14 for a, b in share)
        checks = len(g) if len(g) > 1 else 0
        test = 11+2+4*(2*W+1)+2+checks*(11+6*(2*W+1)+6)
        work = scan+test+(checks+1)*(2*W+1)
        merge = (len(g)-1)*(9*(2*W+1)+14)
        return (2*work+merge+6)*4*F+6*W

    @lru_cache(None)
    def dp(i, k):
        if not k:
            return (0, ()) if i == len(P) else (10**30, ())
        return min((piece(P[i:j])+v, (P[i:j],)+tail)
                   for j in range(i+1, min(len(P), i+3)+1)
                   for v, tail in [dp(j, k-1)]) if i < len(P) else (10**30, ())

    return [(dp(0, k)[0], dp(0, k)[1]) for k in range(5, 16)]


def experiment(mode, seeds, groups=SINGLE):
    g, v = Meter(), Meter()
    g.extra += DIVIDE
    points = {}
    if mode.endswith("+"):
        # 单种子强对照。一次投影后直接自检，缺任一项即失败。
        mode = mode[0]
        w = g.project(g.sample(seeds[0]))
        if mode in "ABC":
            w = g.to_unit(w)
    else:
        for seed in seeds:
            if not g.fill(seed, points):
                break
        assert len(points) == len(P)
        if mode != "G":
            w = g.to_unit(fold(g, list(points.values())))
    if mode in "ABC":
        assert ref.norm(g.raw(w)) == 1
    if mode in "ABC":
        inv = g.normal(w, mode)
        g.send(w+inv)
        v.normal(v.load(g.raw(w)), mode, g.val[inv[0]] if inv else None)
    else:
        if mode == "G":
            ready = points
        else:
            ready = dict(g.project_all(w))
        if mode == "D":
            # 若第一图册不可用，转一次共轭再归一化。
            ready = dict(g.normalize([(q, x if g.scan(x[1]) else g.sig(x))
                                      for q, x in ready.items()]))
        ag = av = None
        for group in groups:
            u = fold(g, [ready[q] for q in group])
            ag = g.combine(ag, g.check(u, group, mode == "D"))
            if mode == "D":
                g.send((u[0], u[2]))
                a, _, b = g.raw(u)
                t = (v.op("read", data=a), 1, v.op("read", data=b))
            else:
                g.send(u)
                t = v.load(g.raw(u))
            av = v.combine(av, v.check(t, group, mode == "D"))
        g.end(ag)
        v.end(av)
    bg, bv = g.bill27(True), v.bill27(False)
    assert bg["bits"] == bv["bits"]
    return bg, bv


def draw(r):
    return tuple(r.getrandbits(H) for _ in range(3))


def retry(first, other, base):
    # 在素数且定向合格时，枚举首种子的全部缺失集合。
    h = Meter()
    h.extra += DIVIDE
    assert not h.fill(first, {})
    one = h.bill27(True)
    proj = one["trips"]-GATE-DIVIDE-2*len(P)-plan(P)[0]
    direct = Meter()
    direct.project(direct.sample(first))
    assert proj == direct.bill27(True)["trips"]-GATE
    rho = Fraction(N**3-1, 1 << (3*H))
    p1, p2 = [prod(1-Fraction(1, q**k) for q in P) for k in (1, 2)]
    good = rho*(p1+rho*(p2-p1))
    invalid = clock(GATE+DIVIDE+3, 3*H, 0, True)
    bad2 = clock(one["trips"]+3, 6*H, 0, True)
    total = (1-rho)*invalid+rho*p1*base["ticks"]+rho*(1-p1)*(1-rho)*bad2
    ok = 0

    def pruned(group, missing):
        if len(group) == 1:
            return 2
        k = plan(group)[1]
        a, b = group[:k], group[k:]
        return sum(edge(rest)+pruned(side, missing) for side, rest in ((a, b), (b, a))
                   if missing.intersection(side))

    for mask in range(1, 1 << len(P)):
        missing = {q for i, q in enumerate(P) if mask >> i & 1}
        mass = Fraction(prod(q-1 for q in P if q not in missing), M)
        pass2 = Fraction(prod(q-1 for q in missing), prod(missing))
        extra = proj+pruned(P, missing)
        fail = clock(one["trips"]+extra, 6*H, 0, True)
        hit = base["ticks"]+4*F*extra+3*H
        total += rho*rho*mass*(pass2*hit+(1-pass2)*fail)
        ok += mass*pass2
    assert p1+ok == p2
    print("retry", "invalid", invalid, "bad2", bad2, "maxfail", fail, "maxhit", hit,
          "mean", float(total), "G", float(total/good), "oneG", float(
              ((1-rho)*invalid+rho*(1-p1)*one["ticks"]+rho*p1*base["ticks"])/(rho*p1)))
    print("branches", *map(float, (1-rho, rho*p1, rho*(1-p1)*(1-rho),
                                  rho*rho*(1-p2), rho*rho*(p2-p1))))
    print("costs", "retry_delta", float(total/good-base["ticks"]),
          "first_all", 4*invalid+base["ticks"], "rotate", len(P)*11*4*F)
    for count in (3, 4, 30, 42, 45):
        print("send", count, count*(4*F+W))
    test = Meter()
    test.extra += DIVIDE
    points = {}
    print("missing", test.fill(other, points), test.bill27(True))
    print("again", test.fill(other, points), test.bill27(True))
    print("repair", experiment("G", [other, first])[0])
    print("zero subset", experiment("G", [(1, 0, 0), first])[0])


def main():
    assert gate(N) and ref.gate(A, B, M) and ref.power(ref.X, N) == ref.sig(ref.X)
    dp = partition()
    for value, groups in dp:
        print("dp", value, groups)
    chosen = min(dp[:-1])[1]
    best = min(dp)[1]
    print("plan", plan(P), "best", best)
    r = Random(270013)
    valid = []
    trials = 0
    while len(valid) < 2:
        seed = draw(r)
        trials += 1
        if max(seed) >= N or not any(seed):
            continue
        tmp = Meter()
        missing = tmp.fill(seed, {})
        valid.append((seed, missing))
        print("draw", trials, seed, missing, tmp.bill27(True))
    first = next(x for x, fail in valid if not fail)
    scores = {}
    for mode in list("ABCDEFG")+["A+", "B+", "C+", "D+", "E+"]:
        groups = chosen if mode == "F" else best if mode == "G" else SINGLE
        g, v = experiment(mode, [first], groups)
        print(mode, "gen", g, "ver", v, "both", g["ticks"]+v["ticks"])
        scores[mode] = g["ticks"]+v["ticks"]
    print("saved", scores["D+"]-scores["G"], scores["D"]-scores["G"])
    delta = None
    for value, groups in dp:
        g, v = experiment("G", [first], groups)
        print("compare", len(groups), g["peak"], v["peak"], g["ticks"]+v["ticks"])
        cur = g["ticks"]+v["ticks"]-value
        assert delta is None or delta == cur
        delta = cur
    rho = Fraction(N**3-1, 1 << (3*H))
    p1, p2 = [prod(1-Fraction(1, q**k) for q in P) for k in (1, 2)]
    print("prob", *map(float, (rho, p1, p2, rho*(p1+rho*(p2-p1)))))
    retry(first, valid[1][0], g)


if __name__ == "__main__":
    main()
