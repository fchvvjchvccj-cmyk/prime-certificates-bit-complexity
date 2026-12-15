"""第二十六轮。复用 E0a 的三次环算术，独立生成三份直线程序与成本记录。"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, prod

import cubic_gate as ref

N = 4640433884274959494852856792666394498509844873145428265652613367
A, B = 1173861203769, 5545474114058
P = tuple(q for q in range(7, 151, 6) if ref.prime_small(q))
M = prod(P)
ref.n, ref.t = N, 1


@lru_cache(None)
def factor(group):
    # 仅按六次单位旋转。始终选取正坐标且同向的核生成元。
    a, b = 1, 0
    for p in group:
        c, d = ref.eisen(p, N)
        a, b = a*c-b*d, a*d+b*c+b*d
        while min(a, b) < 0:
            a, b = -b, a+b
    assert a*a+a*b+b*b == prod(group) and (a-b*N) % prod(group) == 0
    return a, b


@lru_cache(None)
def chain(targets):
    # 穷举严格递增加法链，按步数迭代加深。只用于小末端分组。
    def search(nodes, left):
        todo = set(targets).difference(nodes)
        if not todo:
            return ()
        if len(todo) > left or nodes[-1] << left < max(todo):
            return None
        choices = {i+j: (i, j) for i, j in combinations_with_replacement(nodes, 2)
                   if nodes[-1] < i+j <= min(todo)}
        for k in sorted(choices, reverse=True):
            out = search(nodes+(k,), left-1)
            if out is not None:
                return (choices[k],)+out
        return None
    for depth in range(max(targets)):
        ans = search((1,), depth)
        if ans is not None:
            return ans
    raise AssertionError(targets)


def target(group, top):
    # 两叶互换互补因子。顶层只在一组额外验证。
    pairs = [factor((p,)) for p in group]
    if top:
        pairs.append(factor(group))
    return tuple(sorted({k for pair in pairs for k in pair}))


@lru_cache(None)
def action(group):
    # 计算同一个有向理想的生成元。选择正负号及旋转以降低联合二进制代价。
    a, b = factor(group)
    choices = []
    for low in (a, b):
        high = a+b
        digits = tuple(((high >> i) & 1, (low >> i) & 1)
                       for i in reversed(range(high.bit_length())))
        cost = len(digits)-1+sum(any(d) for d in digits[1:])+int((1, 1) in digits)
        # 正号对应 (a+b)+bω²，负号旋转后对应 (a+b)+aω。
        choices.append((cost, 2 if low == b else 1, digits))
    return min(choices)


@lru_cache(None)
def tree(group, top):
    # 只在固定升序、连续二分、末端一或两叶的图族内求最少环乘。
    if len(group) == 1:
        return (len(chain(target(group, True))) if top else 0, 0, False)
    opts = []
    if len(group) == 2 and (not top or max(target(group, True)) <= 12):
        opts.append((len(chain(target(group, top))), 0, False))
    for i in range(1, len(group)):
        x, y = group[:i], group[i:]
        for left in ((False, True) if top else (False,)):
            cost = action(x)[0]+action(y)[0]
            cost += tree(x, left)[0]+tree(y, top and not left)[0]
            opts.append((cost, i, left))
    return min(opts)


class Circuit:
    def __init__(self):
        self.val = [0, 1]
        self.ops = []
        self.ring = Counter()
        self.extra = 0

    def op(self, kind, *args, data=None):
        x, y = (self.val[j] for j in args) if args else (0, 0)
        if kind == "read":
            assert 0 <= data < N
            z = data
        elif kind in ("test", "ne"):
            assert (x == y) == (kind == "test")
            z = 0
        elif kind == "+":
            z = x+y
        elif kind == "-":
            z = x-y
        else:
            assert kind == "*"
            z = x*y
        self.ops.append((kind, args))
        self.val.append(z % N)
        return len(self.val)-1

    def load(self, x):
        return tuple(self.op("read", data=v) for v in x)

    def add(self, x, y):
        return self.op("+", x, y)

    def sub(self, x, y):
        return self.op("-", x, y)

    def times(self, x, y):
        return self.op("*", x, y)

    def inverse(self, x):
        # 仅生成端试算。指数由输入减二取得，失败则放弃，素性验证不使用费马假设。
        z = 1
        self.extra += 1
        for bit in format(N-2, f"0{N.bit_length()+1}b"):
            self.extra += 1
            z = self.times(z, z)
            if bit == "1":
                z = self.times(z, x)
        self.op("test", self.times(x, z), 1)
        return z

    def twice(self, x):
        return self.add(x, x)

    def four(self, x):
        return self.twice(self.twice(x))

    def mul(self, u, v):
        # 比较用同一三次环公式。平方复用三个对称交叉项。
        self.ring["sq" if u == v else "mul"] += 1
        a, b, c = u
        x, y, z = v
        plus, m = self.add, self.times
        ax, by, cz = m(a, x), m(b, y), m(c, z)
        if u == v:
            s, t, r = [self.twice(m(i, j)) for i, j in ((a, b), (a, c), (b, c))]
        else:
            s, t, r = plus(m(a, y), m(b, x)), plus(m(a, z), m(c, x)), plus(m(b, z), m(c, y))
        e = plus(r, cz)
        ans = plus(ax, e), plus(plus(s, cz), self.four(e)), plus(plus(t, by), plus(self.four(cz), e))
        assert self.raw(ans) == ref.mul(self.raw(u), self.raw(v))
        return ans

    def raw(self, u):
        return tuple(self.val[i] for i in u)

    def sig(self, u):
        self.ring["sig"] += 1
        a, b, c = u
        b2, c2 = self.twice(b), self.twice(c)
        s = self.add(self.add(a, self.add(b, b2)), self.four(c2))
        v = s, self.add(b, self.add(c, c2)), self.sub(0, self.add(b, c2))
        assert self.raw(v) == ref.sig(self.raw(u))
        return v

    def eq(self, x, y):
        for i, j in zip(x, y):
            self.op("test", i, j)

    def norm(self, x):
        y = self.sig(x)
        z = self.mul(x, self.mul(y, self.sig(y)))
        assert self.raw(z)[1:] == (0, 0)
        return z[0]

    def power(self, x, e):
        assert e > 0
        y = x
        for bit in bin(e)[3:]:
            y = self.mul(y, y)
            if bit == "1":
                y = self.mul(y, x)
        return y

    def bank(self, u, targets):
        powers = {1: u}
        for a, b in chain(targets):
            powers[a+b] = self.mul(powers[a], powers[b])
        return powers

    def joint(self, u, group):
        _, turn, digits = action(group)
        v = self.sig(u)
        if turn == 2:
            v = self.sig(v)
        bank = {(1, 0): u, (0, 1): v}
        if (1, 1) in digits:
            bank[1, 1] = self.mul(u, v)
        x = bank[digits[0]]
        for d in digits[1:]:
            x = self.mul(x, x)
            if any(d):
                x = self.mul(x, bank[d])
        a, b = factor(group)
        return x, (a+b+(b*N*N if turn == 2 else a*N)) % M

    def project_all(self, root):
        # 根到叶的乘子恰好覆盖其余因子，所有叶均来自同一已备根。
        def visit(x, e, group):
            if len(group) == 1:
                assert gcd(e, M) == M//group[0]
                yield group[0], x
                return
            k = len(group)//2
            a, b = group[:k], group[k:]
            for part, rest in ((a, b), (b, a)):
                child, power = self.joint(x, rest)
                yield from visit(child, e*power % M, part)

        return list(visit(root, 1, P))

    def normalize(self, points):
        # 一次试逆、三次前后缀乘法和两次逐点归一化。样例统一用 X 系数作分母。
        prefix = []
        for _, (_, b, _) in points:
            prefix.append(self.times(prefix[-1], b) if prefix else b)
        r = self.inverse(prefix[-1])
        out = []
        for i in reversed(range(len(points))):
            q, (a, b, z) = points[i]
            inv = self.times(r, prefix[i-1]) if i else r
            if i:
                r = self.times(r, b)
            out.append((q, (self.times(a, inv), 1, self.times(z, inv))))
        return out[::-1]

    def bill(self, name, output=()):
        # 最后使用位置分配槽，临时累加器、游标和模数等另列。固定轨数，不随位长增长。
        last = {a: i for i, (_, args) in enumerate(self.ops, 2) for a in args}
        last.update({i: len(self.val) for i in output})
        live = {0, 1}
        mem = {0: 0, 1: 1}
        peak = 0
        for i, (op, args) in enumerate(self.ops, 2):
            assert set(args) <= live
            if op not in ("test", "ne"):
                live.add(i)
                mem[i] = self.val[i]
            if args:
                x, y = (mem[j] for j in args)
                if op in ("test", "ne"):
                    assert (x == y) == (op == "test")
                else:
                    assert mem[i] == {"+": x+y, "-": x-y, "*": x*y}[op] % N
            peak = max(peak, len(live))
            for j in set(args+(i,)):
                if j > 1 and last.get(j, i) == i:
                    live.discard(j)
                    mem.pop(j, None)
        assert all(mem[i] == self.val[i] for i in output)
        counts = Counter(k for k, _ in self.ops)
        width, rows = 96, N.bit_length()+1
        assert peak+8 <= width
        # 每一标量操作一次往返。乘法另用一次初始化、每位两次往返。
        trips = len(self.ops)+2*rows*counts["*"]+self.extra
        frame = (width+1)*rows+1
        payload = rows*counts["read"]
        # 带标志模数读入、初始帧、写入常数一、标量操作、负载读取、尾检及停机。
        ticks = 2*rows+1+frame+4*frame*(trips+1)+payload+(1 if output else 2)
        print(name, dict(self.ring), dict(counts), "peak", peak, "load", payload,
              "trips", trips+1, "stack", frame+4*frame*(trips+1), "ticks", ticks)
        return ticks


def build_root():
    assert factor(P) == (A, B) and M == A*A+A*B+B*B
    assert gcd(M, 3*B) == gcd(N, 13) == 1 and (N*N+N+1) % M == 0
    assert ref.gate(A, B, M) and all(ref.prime_small(q) for q in P)
    beta = ref.divide(N, -1, A, B)
    u, v = (ref.act(ref.seed(c), *beta) for c in (4, 5))
    k = M//7*pow(M//7, -1, 7) % M
    w = ref.mul(u, ref.power(v, k))
    # 逐字调用原验证脚本，单独记录它在解释共轭等过程中的全部 mul 调用。
    original = ref.mul
    calls = Counter()
    def trace(x, y):
        calls["same" if x == y else "other"] += 1
        return original(x, y)
    try:
        ref.mul = trace
        old, _ = ref.validate(A, B, P, [w])
    finally:
        ref.mul = original
    print("reference mul calls", sum(calls.values()), dict(calls))
    assert gcd(old, N) == 1
    return w, old


def standard(w, old, shared, single=False):
    c = Circuit()
    x = c.load(w)
    c.op("test", c.norm(x), 1)
    seen = []
    acc = 1

    def record(q, left, right, e, f):
        # 可提前累积，但仅在顶层通过后才赋予降阶语义。
        nonlocal acc
        assert gcd(e-f, M) == M//q
        # 以下三项为云端对照检查，不计入被测直线程序。
        assert c.raw(left) == ref.power(w, e % M)
        assert c.raw(right) == ref.power(w, f % M)
        if shared and not single:
            print("edge", q, e % M, f % M)
        seen.append(q)
        if single:
            # 只承诺存在同一素因子。固定使用常数坐标，可能漏掉有效证据。
            acc = c.times(acc, c.sub(left[0], right[0]))
            return
        d = c.norm(tuple(c.sub(a, b) for a, b in zip(left, right)))
        x0, x1, x2 = ref.power(w, M//q)
        assert gcd(c.val[d], N) == gcd(ref.norm((x0-1, x1, x2)), N)
        acc = c.times(acc, d)

    def visit(u, e, group, top):
        _, split, first = tree(group, top)
        if not single:
            print("visit", group, "split", split, "top", top, "left", first)
        if split:
            left, right = group[:split], group[split:]
            for part, rest, check in ((left, right, first), (right, left, top and not first)):
                v, k = c.joint(u, rest)
                visit(v, e*k % M, part, check)
            return
        if len(group) == 1:
            if top:
                a, b = factor(group)
                bank = c.bank(u, target(group, True))
                c.eq(bank[a], c.sig(bank[b]))
            record(group[0], u, (1, 0, 0), e, 0)
            return
        bank = c.bank(u, target(group, top))
        if top:
            a, b = factor(group)
            c.eq(bank[a], c.sig(bank[b]))
        for q, r in (group, group[::-1]):
            a, b = factor((r,))
            record(q, bank[a], c.sig(bank[b]), a*e, b*N*e)

    if shared:
        visit(x, 1, P, True)
        chain_ops = c.ring["mul"]+c.ring["sq"]-2*(1+(0 if single else len(P)))
        assert chain_ops == tree(P, True)[0]
    else:
        c.eq(c.power(x, A), c.sig(c.power(x, B)))
        for q in P:
            a, b = factor(tuple(r for r in P if r != q))
            record(q, c.power(x, a), c.sig(c.power(x, b)), a, b*N)
    assert sorted(seen) == list(P)
    if single:
        c.op("ne", acc, 0)
        return c.bill("one coordinate")
    # 乘同一个范数积的逆元证实它为单位。逆元也从带上读入并验证。
    assert gcd(c.val[acc], N) == gcd(old, N)
    inv = c.op("read", data=pow(c.val[acc], -1, N))
    c.op("test", c.times(acc, inv), 1)
    return c.bill("shared" if shared else "direct")


def chart(w):
    c = Circuit()
    gen = Circuit()
    src = gen.load(w)
    sizes = []
    points = gen.normalize(gen.project_all(src))
    assert tuple(q for q, _ in points) == P
    outputs = []
    for q, point in points:
        outputs.extend((point[0], point[2]))
        v = gen.raw(point)
        assert v[1] == 1
        u = c.op("read", data=v[0]), 1, c.op("read", data=v[2])
        a, b = factor((q,))
        bank = c.bank(u, tuple(sorted((a, b))))
        sizes.append(len(bank)-1)
        y, z = bank[a], c.sig(bank[b])
        for i, k in ((0, 1), (0, 2), (1, 2)):
            c.op("test", c.times(y[i], z[k]), c.times(y[k], z[i]))
        print("chart", q, "powers", (a, b), "length", sizes[-1])
    print("shortest separate chains", sum(sizes))
    cost = gen.bill("given root to normalized registers", outputs)
    return cost, c.bill("chart")


def main():
    w, old = build_root()
    print("n, M, factors", N, M, P)
    print("restricted optimum", tree(P, True))
    t0 = standard(w, old, False)
    t1 = standard(w, old, True)
    reduced = standard(w, old, True, True)
    gen, t2 = chart(w)
    print("time saved vs direct", t0-t1, t0-t2, "two arithmetic stages", gen+t2)
    assert t0 > t1 > reduced > t2


if __name__ == "__main__":
    main()
