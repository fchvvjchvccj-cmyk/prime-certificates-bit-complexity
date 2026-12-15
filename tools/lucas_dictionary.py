"""把实际使用的窗口数字组织成加法链，反向分桶后共用连续平方表。"""

from collections import Counter
from functools import lru_cache
from math import gcd, prod

if __package__:
    from .lucas_flex import LucasPlan, _inputs, _prune, flex_bound, plan_lucas
    from .lucas_snowball import _ladder, _plus, _windows
else:
    from lucas_flex import LucasPlan, _inputs, _prune, flex_bound, plan_lucas
    from lucas_snowball import _ladder, _plus, _windows


def _digits(group):
    """只造需要的数字。用已经可用的偶数配对，缺失时加入一个有用的偶数。"""
    odd = sorted({d for _, d in group} - {1})
    available = {1}
    code = {}
    for d in odd:
        if d in available:
            continue
        choices = [x for x in available if x % 2 == 0 and d - x in available]
        if not choices:
            # 偶数取两个已有数之和。优先覆盖后续更多的奇数。
            diffs = {d - x for x in available if x % 2}
            pairs = {}
            for x in sorted(available):
                for y in sorted(diffs):
                    if y - x in available:
                        pairs[y] = (x, y - x)
            if not pairs:
                # 缺口过大时，按二进制补足所需的中间项。
                def fill(t):
                    if t not in available:
                        x = t // 2 if t % 2 == 0 else 1
                        fill(x)
                        fill(t - x)
                        code[t] = x, t - x
                        available.add(t)
                fill(d)
                continue
            step = max(pairs, key=lambda y: (sum(t-y in available for t in odd if t >= d), -y))
            code[step] = pairs[step]
            available.add(step)
            choices = [step]
        e = min(choices)
        code[d] = e, d - e
        available.add(d)
    return code


def _paths(n, width):
    """每个置位到随后若干个置位均可形成一个奇数窗口。"""
    pos = []
    while n:
        low = n & -n
        pos.append(low.bit_length() - 1)
        n -= low
    edges = []
    for i, p in enumerate(pos):
        here = []
        digit = 0
        for j in range(i, min(i + width, len(pos))):
            gap = pos[j] - p
            if gap >= width:
                break
            digit |= 1 << gap
            here.append((j + 1, digit))
        edges.append((p, here))
    return edges


def _segment(edges, penalty):
    """窗口收费加数字的摊销价。最高窗口的起点直接计入平方次数。"""
    length = len(edges)
    costs = [0] * (length + 1)
    path = [None] * length
    for i in range(length - 1, -1, -1):
        pos, options = edges[i]
        best = None
        for j, d in options:
            cost = (costs[j] if j < length else pos * 100) + 100 + penalty[d]
            if best is None or cost <= best:
                best, path[i] = cost, (j, d)
        costs[i] = best
    group = []
    i = 0
    while i < length:
        j, d = path[i]
        group.append((edges[i][0], d))
        i = j
    return group


@lru_cache(maxsize=256)
def _choose(n, adaptive=True):
    """先估价筛选，再核算构造数字的真实成本。"""
    size = n.bit_length()
    w = max(2, min(8, size.bit_length() - 4))
    candidates = []
    for t in range(max(1, w - 2), w + 3):
        g = _windows(n, t, True)
        candidates.append(g)
    if adaptive and size >= 28:
        for t, extra in ((w, 2), (w + 1, 2), (w, 3), (0, 3)):
            edges = _paths(n, w + extra)
            alphabet = range(1 << (w + extra))
            if t:
                penalty = [0 if d < 1 << t else 95 for d in alphabet]
            else:
                freq = Counter(d for _, options in edges for _, d in options)
                penalty = [200 // max(1, freq[d]) for d in alphabet]
            for _ in range(5):
                group = _segment(edges, penalty)
                if group == candidates[-1]:
                    break
                candidates.append(group)
                freq = Counter(d for _, d in group)
                penalty = [100 // freq[d] if d in freq else 101 for d in alphabet]
                penalty[1] = 0
    best = None
    for group in candidates:
        price = group[-1][0] + len(group) - 1
        if best and price + len({d for _, d in group}) - 1 >= best[0]:
            continue
        digits = _digits(group)
        price += len(digits)
        if best is None or price < best[0]:
            best = price, group, digits
    return best


def _merge(group, digits, table, add):
    """表项可以是指数或重放下标，零只表示桶为空。"""
    buckets = {}
    for shift, d in group:
        buckets[d] = add(buckets.get(d, 0), table[shift])
    for d in sorted(digits, reverse=True):
        value = buckets.pop(d, 0)
        if value:
            for x in digits[d]:
                buckets[x] = add(buckets.get(x, 0), value)
    if buckets.keys() != {1}:
        raise ArithmeticError("数字分桶未归并到单位桶")
    return buckets[1]


def _reverse(plans):
    """沿数字链从大到小分配桶。多个指数共享同一张平方表。"""
    height = max(g[-1][0] for _, g, _ in plans)
    limit = height
    code = _ladder(height)
    table = [1 << j for j in range(height + 1)]
    for _, group, digits in plans:
        limit += len(group) + len(digits) - 1
        total = _merge(group, digits, table, lambda i, j: _plus(code, i, j))
        if total != sum(d << pos for pos, d in group):
            raise ArithmeticError("单位桶的指数不符")
    if len(code) > limit:
        raise ArithmeticError("超过窗口共享界")
    return code


def _emit(code, scale, targets, adaptive):
    programs = [_choose(t, adaptive) for t in targets if t > 1]
    if programs:
        for e, (x, y) in _reverse(programs).items():
            code.setdefault(scale * e, (scale * x, scale * y))


def _tree(code, start, factors, adaptive):
    """小分支共享平方表，大分支按因子个数平分。"""
    if not factors:
        return
    if len(factors) > 6:
        left, right = factors[::2], factors[1::2]
        x, y = prod(left), prod(right)
        _emit(code, start, (x, y), adaptive)
        _tree(code, start * y, left, adaptive)
        _tree(code, start * x, right, adaptive)
        return
    p = prod(factors)
    _emit(code, start, (p // q for q in factors), adaptive)
    _emit(code, start * (p // factors[0]), (factors[0],), adaptive)


def _splits(r, odd):
    """固定窗口先筛选重复因子的切分点，只对少数候选做动态规划。"""
    if r.bit_length() < 64:
        return
    trials = []
    for q in odd:
        t = q
        while t.bit_length() <= 56 and r % t == 0:
            x = r // t
            width = max(2, min(9, x.bit_length().bit_length() - 4))
            g = _windows(x, width, True)
            score = g[-1][0] + len(g) + _choose(t, False)[0]
            trials.append((score, t))
            t *= q
    for _, t in sorted(trials)[:2]:
        yield t


def _residues(p, d, height):
    """在第二段平方表上找 p·2^i = j·d + y，预选能缩短第一段的余数 y。"""
    width = max(2, min(8, d.bit_length().bit_length() - 4))
    trials = []
    for i in range(1, height + 1):
        j, y = divmod(p << i, d)
        # 偶数余数来自上一个余数的直接倍增，保留最短的一个即可。
        if not y % 2 or gcd(j, p) != 1:
            continue
        price = max(p.bit_length(), y.bit_length())
        v = y
        while v:
            v >>= (v & -v).bit_length() - 1 + width
            price += 1
        trials.append((price, i, y))
    for _, i, y in sorted(trials)[:3]:
        yield i, y


def _codes(h, odd, adaptive, cross=True):
    r = h // prod(odd)
    root = {}
    _emit(root, 1, (r,), adaptive)
    # 大因子不对称时，先选一个因子作公共起点，再联合求另一个因子和小补积。
    pair = len(odd) >= 2 and odd[-2].bit_length() >= 12
    if not pair or h.bit_length() <= 256:
        code = root.copy()
        _tree(code, r, odd, adaptive)
        yield code, None
    if pair:
        f = odd[:-2]
        s = prod(f)
        for p, q in ((odd[-1], odd[-2]), (odd[-2], odd[-1])):
            code = root.copy()
            _emit(code, r * p, (q, s), adaptive)
            _tree(code, r * p * q, f, adaptive)
            fixed = code.copy()
            _emit(fixed, r, (p, q * s), adaptive)
            yield fixed, None
            if cross:
                height = _choose(q, adaptive)[1][-1][0]
                for i, y in _residues(p, q * s, height):
                    variant = code.copy()
                    _emit(variant, r, (p, y), adaptive)
                    yield variant, (p, (r * p) << i, r * y)
    for t in _splits(r, odd):
        code = {}
        _emit(code, 1, (r // t,), adaptive)
        _emit(code, r // t, (t,), adaptive)
        _tree(code, r, odd, adaptive)
        yield code, None


def _indexed(m, odd):
    """快速模式直接写入短下标，跳过大整数指数哈希及全表配对。"""
    steps = []

    def add(i, j):
        if i and j:
            steps.append((i, j))
            return len(steps) + 1
        return i or j

    def block(start, targets):
        programs = [_choose(t, False) for t in targets]
        height = max(g[-1][0] for _, g, _ in programs)
        table = [start]
        for _ in range(height):
            table.append(add(table[-1], table[-1]))
        before = len(steps)
        outputs = []
        for _, group, digits in programs:
            outputs.append(_merge(group, digits, table, add))
        if len(steps) - before > sum(len(g) + len(d) - 1 for _, g, d in programs):
            raise ArithmeticError("超过窗口归并界")
        return outputs

    r = (m // 2) // prod(odd)
    root, = block(1, [r])
    slots = {}
    tail = odd
    if len(odd) >= 2 and odd[-2].bit_length() >= 12:
        p, q = odd[-1], odd[-2]
        tail = odd[:-2]
        s = prod(tail)
        rp, slots[p] = block(root, [p, q * s])
        root, slots[q] = block(rp, [q, s])
    if tail:
        s = prod(tail)
        slots.update(zip(tail, block(root, [s // q for q in tail])))
        root, = block(slots[tail[0]], [tail[0]])
    return LucasPlan(m + 1, tuple(steps), root, tuple((q, slots[q], 0, -1) for q in odd))


def plan_dictionary(m, factors, *, mode="compact", weights=(1, 1)):
    """默认限制总步数，安全模式同时限制两类操作，快速模式只核对堆上界。"""
    qs, _ = _inputs(m, factors)
    if mode not in ("compact", "safe", "quick"):
        raise ValueError("未知模式")
    if len(weights) != 2 or any(not isinstance(x, int) or x <= 0 for x in weights):
        raise ValueError("需要两个正整数权重")
    return _search(m, qs, mode, tuple(weights))


@lru_cache(maxsize=64)
def _search(m, qs, mode, weights, adaptive=True, cross=True):
    quick = mode == "quick"
    # 短指数难以摊薄建表开销。奇因子超过直接分组上限时沿用堆分叉。
    if quick and (m.bit_length() < 64 or len(qs) > 7):
        return plan_lucas(m, qs, mode="fast", weights=weights)
    best = None if quick else plan_lucas(m, qs, mode=mode, weights=weights)
    cap = flex_bound(m, qs, "fast") if quick else len(best.parents)
    if mode == "safe":
        max_s, max_m = best.counts

    def score(c):
        s, t = c.counts
        return weights[0] * s + weights[1] * t, s + t, t

    h, odd = m // 2, qs[1:]
    if odd == (3, 5) and (h // 15).bit_count() == 1 and weights == (1, 1) and mode != "safe":
        return plan_lucas(m, qs, mode="fast" if quick else mode)
    if quick:
        plan = _indexed(m, odd)
        if len(plan.parents) <= cap and plan.verify(qs):
            return plan
        return plan_lucas(m, qs, mode="fast", weights=weights)
    for code, extra in _codes(h, odd, adaptive, cross):
        candidate = _prune(code, h, odd, True, extra=extra)
        if candidate is None or len(candidate.parents) > cap:
            continue
        if mode == "safe":
            s, t = candidate.counts
            if s > max_s or t > max_m:
                continue
        if score(candidate) < score(best):
            best = candidate
    if not best.verify(qs):
        raise ArithmeticError("计划的指数或检验条件无效")
    return best
