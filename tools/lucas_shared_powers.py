"""构造 Lucas 共享加法链，用同一套下标计算同底数的多个模幂。"""

import argparse
import json
from collections.abc import Iterable
from dataclasses import dataclass
from heapq import heapify, heappop, heappush, nsmallest
from math import gcd, prod

if __package__:
    from .lucas_snowball import _Program, _joint_width, _plan, _tree, _windows, vector_bound
else:
    from lucas_snowball import _Program, _joint_width, _plan, _tree, _windows, vector_bound


@dataclass(frozen=True)
class SharedChain:
    """下标 0 表示指数 1，parents[i-1] 是指数 i 号位置的两个前驱。"""

    exponents: tuple[int, ...]
    parents: tuple[tuple[int, int], ...]
    m_index: int
    quotient_indices: tuple[tuple[int, int], ...]

    @property
    def squarings(self) -> int:
        """只数重放时真正执行的同下标模乘。"""
        return sum(i == j for i, j in self.parents)

    def _replay(self, base: int, modulus: int, count: int) -> list[int]:
        if modulus <= 0:
            raise ValueError("模数必须为正")
        values = [base % modulus]
        for i in range(count):
            left, right = self.parents[i]
            values.append(values[left] * values[right] % modulus)
        return values

    def mod_powers(self, base: int, modulus: int) -> tuple[int, dict[int, int]]:
        """返回底数的 m 次幂，以及按 q 索引的 m/q 次幂，均取模。"""
        values = self._replay(base, modulus, len(self.parents))
        return values[self.m_index], {q: values[i] for q, i in self.quotient_indices}

    def lucas_conditions(self, base: int) -> bool:
        """只检查给定因子的 Lucas 条件。因子完整性、素性由调用者另验。"""
        modulus = self.exponents[self.m_index] + 1
        half = dict(self.quotient_indices).get(2)
        if (half is None or modulus % 2 == 0 or not self.parents
                or self.m_index != len(self.parents) or self.parents[-1] != (half, half)):
            raise ValueError("需要含因子 2 且最后由半指数平方得到 m 的链")
        # 对奇模数，半指数幂等于负一等价于费马条件和因子 2 的互素条件。
        values = self._replay(base, modulus, len(self.parents) - 1)
        return values[half] == modulus - 1 and all(
            gcd(values[i] - 1, modulus) == 1 for q, i in self.quotient_indices if q != 2)


def operation_bound(m: int, qs: Iterable[int], strategy: str) -> int:
    """对已验证的输入，给出完整重放的模乘总数上界（包括平方）。"""
    def binary(n: int) -> int:
        return n.bit_length() + n.bit_count() - 2

    factors = set(qs)
    if not factors:
        return binary(m)
    p, q, k = prod(factors), min(factors), len(factors)
    d, log_p = (k - 1).bit_length(), p.bit_length() - 1
    fixed = binary(m // p) + binary(q)
    balanced = fixed + 2 * log_p * d - 2 * (k - 1)
    heap = fixed + (d + 1) * log_p - (q.bit_length() - 1)
    if strategy in ("hybrid", "snow", "snow_safe") and k <= 12:
        # 所有商共享一张平方表。宽度 w 时，每个指数至多有向上取整的位数除以 w 个窗口。
        sizes = [(m // f).bit_length() for f in factors]
        direct = max(sizes) - 1 + min(
            sum((size + w - 1) // w + (1 << w) - 3 for size in sizes)
            for w in range(1, min(8, max(sizes).bit_length()) + 1))
        if strategy == "snow" and 2 <= k <= 8:
            b = max(sizes)
            direct = min(direct, vector_bound(k, b, _joint_width(k, b)))
        return min(balanced, heap, direct + binary(q))
    if strategy in ("best", "hybrid", "hybrid_safe", "snow", "snow_safe"):
        return min(balanced, heap)
    if strategy == "heap":
        return heap
    if strategy == "fused":
        return balanced
    return fixed + 2 * log_p * d


def build_chain(m: int, factors: Iterable[int], *, strategy: str = "binary") -> SharedChain:
    """默认沿用旧链。混合搜索以 best 为基准，可要求平方和普通模乘分别不增。"""
    qs = sorted(set(factors))
    if m <= 0 or any(q < 2 for q in qs):
        raise ValueError("m 必须为正，因子必须大于 1")
    remainder, residue = divmod(m, prod(qs))
    if residue:
        raise ValueError("去重后的因子乘积必须整除 m")
    if strategy in ("snow", "snow_safe"):
        return _snowball(m, qs, _hybrid(m, qs, remainder, False), strategy == "snow_safe")
    if strategy in ("hybrid", "hybrid_safe"):
        return _hybrid(m, qs, remainder, strategy == "hybrid_safe")
    if strategy in ("best", "safe"):
        # 选链时不接触底数或模数，重放时只执行获选的一条链。
        old = build_chain(m, qs)
        candidates = [old]
        for method in ("fused", "heap"):
            c = build_chain(m, qs, strategy=method)
            if (strategy == "best" or
                    (c.squarings <= old.squarings and
                     len(c.parents) - c.squarings <= len(old.parents) - old.squarings)):
                candidates.append(c)
        return min(candidates, key=lambda chain: (len(chain.parents), chain.squarings))
    if strategy not in ("binary", "fused", "heap"):
        raise ValueError("未知构链策略")

    exponents = [1]
    index = {1: 0}
    parents = []
    outputs = []

    def add(i: int, j: int) -> int:
        e = exponents[i] + exponents[j]
        if e not in index:
            index[e] = len(exponents)
            exponents.append(e)
            parents.append((i, j))
        return index[e]

    def scale(start: int, n: int) -> int:
        # 最高位的 1 已由起点给出，每个后续位只需倍增和至多一次加法。
        current = start
        for bit in bin(n)[3:]:
            current = add(current, current)
            if bit == "1":
                current = add(current, start)
        return current

    def pair(start: int, x: int, y: int) -> tuple[int, int]:
        # 依次累乘公共位、各自独有的位。空积不产生指令。
        ladder = [start]
        for _ in range(max(x, y).bit_length() - 1):
            ladder.append(add(ladder[-1], ladder[-1]))

        def fold(mask: int, acc: int | None) -> int | None:
            while mask:
                bit = mask & -mask
                term = ladder[bit.bit_length() - 1]
                acc = term if acc is None else add(acc, term)
                mask -= bit
            return acc

        common = fold(x & y, None)
        first = fold(x & ~y, common)
        second = fold(y & ~x, common)
        assert first is not None and second is not None
        return first, second

    # 叶子下标对应排序后的因子。相同乘积的不同子树仍有独立的下标。
    weights = qs.copy()
    children = {}

    def merge(i: int, j: int) -> int:
        node = len(weights)
        weights.append(weights[i] * weights[j])
        children[node] = (i, j)
        return node

    def balanced(lo: int, hi: int) -> int:
        if hi - lo == 1:
            return lo
        mid = (lo + hi) // 2
        return merge(balanced(lo, mid), balanced(mid, hi))

    def smallest_first() -> int:
        heap = [(q, i) for i, q in enumerate(qs)]
        heapify(heap)
        while len(heap) > 1:
            _, i = heappop(heap)
            _, j = heappop(heap)
            node = merge(i, j)
            heappush(heap, (weights[node], node))
        return heap[0][1]

    def share(node: int, start: int) -> None:
        # 不变式为 exponents[start] * weights[node] == m。
        if node not in children:
            outputs.append((weights[node], start))
            return
        i, j = children[node]
        if strategy == "binary":
            share(i, scale(start, weights[j]))
            share(j, scale(start, weights[i]))
        else:
            left, right = pair(start, weights[j], weights[i])
            share(i, left)
            share(j, right)

    root = scale(0, remainder)
    if qs:
        tree = smallest_first() if strategy == "heap" else balanced(0, len(qs))
        share(tree, root)
        outputs.sort()
        # 最小因子对应的商已得到，补上这个因子即可得到 m。
        q, i = outputs[0]
        m_index = scale(i, q)
    else:
        m_index = root
    return SharedChain(tuple(exponents), tuple(parents), m_index, tuple(outputs))


def chain_lower_bound(m: int, factors: Iterable[int]) -> int:
    """给定合法输入，按相邻目标间的最大倍增速度给出完整加法链下界。"""
    return _gap_cost(tuple(sorted({1, m, *(m // q for q in factors)})))


def _gap_cost(targets: tuple[int, ...]) -> int:
    return sum(((y - 1) // x).bit_length() for x, y in zip(targets, targets[1:]))


def _beam(targets: set[int], budget: int, width: int, *, enrich: bool = False) -> _Program | None:
    """从最大目标反向拆分。仅保留有限个候选，预算内没找到更短链就回退。"""
    initial = tuple(sorted(targets | {1}))
    if _gap_cost(initial) >= budget:
        return None
    # 每拆一次就固定一个最大指数，故后续只依赖剩下的有序目标。
    front = {initial: ()}
    for depth in range(1, budget):
        choices = {}
        for state, steps in front.items():
            top, rest = state[-1], state[:-1]
            need = set(rest)
            if any(top - x in need for x in rest):
                # 已知两个加数时无需引入新目标。
                x = next(x for x in rest if top - x in need)
                parts = (x,)
            else:
                # 除了已有项，尝试对半、近似三等分和按低位分割。
                parts = need | {top // 2, top // 3, top & -top, top % 4, top % 8}
                if enrich:
                    # 尝试把连续置位或两段相同的位串拆成平移后的同一项。
                    parts.update(top // d for d in (5, 7, 9, 15, 17, 33) if top % d == 0)
                    parts.update(1 << j for j in range(top.bit_length() - 1)
                                 if top & (1 << j))
                    parts.update(top % z for z in rest if z > 1)
            for x in parts:
                y = top - x
                if not x or not y or (x > y and y in parts):
                    continue
                new = tuple(sorted(need | {x, y}))
                if new in choices:
                    continue
                if len(new) == 1:
                    return {i + j: (i, j) for i, j in (*steps, (x, y))}
                if len(new) > budget - depth:
                    continue
                lb = _gap_cost(new)
                if lb + depth >= budget:
                    continue
                # 下界相同则倾向保留目标少、最大项稀疏的状态。
                rank = (lb, len(new), new[-1].bit_count(), new[-1])
                choices[new] = (rank, steps + ((x, y),))
        if not choices:
            return None
        front = {s: choices[s][1] for s in nsmallest(width, choices, key=lambda s: choices[s][0])}
    return None


def _buckets(groups: list[list[tuple[int, int]]], avoid_square: bool) -> _Program:
    """多目标共用平方梯，按奇数系数分桶，倒序累加各桶的后缀和。"""
    code = {}

    def plus(x, y):
        if x and y:
            code.setdefault(x + y, (x, y))
        return x + y

    for i in range(max(g[-1][0] for g in groups)):
        plus(1 << i, 1 << i)
    for group in groups:
        bucket = {}
        for i, digit in group:
            bucket[digit] = plus(bucket.get(digit, 0), 1 << i)
        # 把系数 1 的桶提前作累积初值，避免前两次相同后缀相加产生额外平方。
        total = bucket.pop(1, 0) if avoid_square else 0
        suffix = 0
        for digit in range(max(bucket, default=0), 0, -1):
            suffix = plus(suffix, bucket.get(digit, 0))
            total = plus(total, suffix)
    return code


def _block(*targets: int, avoid_square: bool = False) -> _Program:
    """选择局部窗口宽度，计算成本时包含所有预计算。"""
    bits = max(targets).bit_length()
    best = None
    for width in range(1, min(8, bits.bit_length()) + 1):
        groups = [_windows(t, width, avoid_square and bits >= 32) for t in targets]
        # 不去重时，分桶合并和后缀累加共需窗口数加最大系数减二次加法。
        estimate = max(g[-1][0] for g in groups) + sum(
            len(g) + max(d for _, d in g) - 2 for g in groups)
        rank = (estimate, max(g[-1][0] for g in groups))
        if best is None or rank < best[0]:
            best = rank, groups
    code = _buckets(best[1], avoid_square and bits >= 32)
    if bits <= 10 and len(targets) <= 2:
        return _beam(set(targets), len(code), 6) or code
    return code


def _finish(code: _Program, m: int, q: int) -> None:
    """从已有的 m/q 补回 m，保证不超过普通二进制成本。"""
    start = m // q
    if q == 2:
        code[m] = (start, start)
        return
    for e, (i, j) in _block(q).items():
        code.setdefault(start * e, (start * i, start * j))


def _window_tree(qs: list[int], remainder: int, avoid_square: bool) -> _Program:
    """沿最小乘积树逆序展开，每处分叉按局部系数选择窗口。"""
    code = _block(remainder, avoid_square=avoid_square)
    heap = qs.copy()
    heapify(heap)
    merges = []
    while len(heap) > 1:
        x, y = heappop(heap), heappop(heap)
        merges.append((x, y))
        heappush(heap, x * y)
    if qs:
        m = remainder * heap[0]
        for x, y in reversed(merges):
            start = m // (x * y)
            for e, (i, j) in _block(x, y, avoid_square=avoid_square).items():
                code.setdefault(start * e, (start * i, start * j))
        _finish(code, m, qs[0])
    return code


def _compile(m: int, qs: list[int], code: _Program) -> SharedChain:
    # 只保留实际输出的祖先。正整数之和大于每个加数，升序就是合法执行顺序。
    used = {m, 1, *(m // q for q in qs)}
    for e in sorted(code, reverse=True):
        if e in used:
            used.update(code[e])
    exponents = tuple(sorted(used))
    index = {e: i for i, e in enumerate(exponents)}
    parents = tuple((index[code[e][0]], index[code[e][1]]) for e in exponents[1:])
    return SharedChain(exponents, parents, index[m], tuple((q, index[m // q]) for q in qs))


def _balance(candidate: SharedChain, baseline: SharedChain) -> SharedChain | None:
    """保持指数和总数不变，尝试把超额的操作改用另一对已有前驱。"""
    extra = candidate.squarings - baseline.squarings
    slack = len(baseline.parents) - len(candidate.parents)
    if -slack <= extra <= 0:
        return candidate
    values = candidate.exponents
    index = {e: i for i, e in enumerate(values)}
    parents = list(candidate.parents)
    # 保护补回 m 的最后一步，因子 2 的 Lucas 判定依赖它。
    for p, (i, j) in enumerate(candidate.parents[:-1], 1):
        e = values[p]
        if extra > 0 and i == j:
            # 只查附近的加数，避免对长链做全表平方级搜索。
            for k in range(p - 1, max(-1, p - 21), -1):
                other = index.get(e - values[k])
                if other is not None and other != k:
                    parents[p-1] = k, other
                    extra -= 1
                    break
        elif extra < -slack and i != j and e % 2 == 0 and e // 2 in index:
            parents[p-1] = (index[e // 2],) * 2
            extra += 1
        if -slack <= extra <= 0:
            return SharedChain(values, tuple(parents), candidate.m_index, candidate.quotient_indices)
    return None


def _hybrid(m: int, qs: list[int], remainder: int, safe: bool) -> SharedChain:
    baseline = build_chain(m, qs, strategy="best")
    lower = chain_lower_bound(m, qs)
    if len(baseline.parents) == lower:
        return baseline
    chosen = baseline

    def consider(code):
        nonlocal chosen
        candidate = _compile(m, qs, code)
        if len(candidate.parents) >= len(chosen.parents):
            return
        if safe:
            candidate = _balance(candidate, baseline)
            if candidate is None:
                return
        chosen = candidate

    for high in ((True, False) if m.bit_length() >= 32 else (False,)):
        consider(_window_tree(qs, remainder, high))
        if 0 < len(qs) <= 12 and len(chosen.parents) > lower:
            direct = _block(*(m // q for q in qs), avoid_square=high)
            _finish(direct, m, qs[0])
            consider(direct)
    if len(chosen.parents) > lower and m.bit_length() <= 20:
        half = 2 in qs
        targets = {m // q for q in qs}
        if not half:
            targets.add(m)
        code = _beam(targets, len(chosen.parents) - int(half), 16)
        if code is not None:
            if half:
                code[m] = (m // 2, m // 2)
            consider(code)
    return chosen


def _trade_squares(c, baseline, m, qs):
    """若两次连续平方超出分项预算，用已有的 x、2x 依次补出 3x 和 4x。"""
    excess = c.squarings - baseline.squarings
    if excess <= 0 or len(c.parents) + excess >= len(baseline.parents):
        return None
    values = c.exponents
    code = {e: (values[i], values[j]) for e, (i, j) in zip(values[1:], c.parents)}
    for e in values[1:-1]:
        x = e // 4
        if e % 4 == 0 and code[e] == (2*x, 2*x) and code.get(2*x) == (x, x):
            code.setdefault(3*x, (2*x, x))
            code[e] = (3*x, x)
            excess -= 1
            if not excess:
                return _balance(_compile(m, qs, code), baseline)
    return None


def _snowball(m, qs, baseline, safe):
    """保留上轮算法的输出作保底，只重放最终选中的一条链。"""
    lower = chain_lower_bound(m, qs)
    if len(baseline.parents) == lower:
        return baseline
    best = baseline

    def consider(code):
        nonlocal best
        c = _compile(m, qs, code)
        if len(c.parents) >= len(best.parents):
            return
        if safe:
            c = _balance(c, baseline) or _trade_squares(c, baseline, m, qs)
            if c is None:
                return
        if len(c.parents) < len(best.parents):
            best = c

    tree = _tree(qs, m // prod(qs))
    if qs:
        _finish(tree, m, qs[0])
    consider(tree)
    if 1 <= len(qs) <= 8 and len(best.parents) > lower:
        targets = tuple(m // q for q in qs)
        direct = _plan(targets)
        _finish(direct, m, qs[0])
        consider(direct)
    if m.bit_length() <= 16 and len(best.parents) > lower:
        half = 2 in qs
        targets = {m // q for q in qs}
        if not half:
            targets.add(m)
        code = _beam(targets, len(best.parents) - int(half), 24, enrich=True)
        if code is not None:
            if half:
                code[m] = (m // 2, m // 2)
            consider(code)
    return best


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("factors", nargs="*", type=int, help="待求商的因子集合")
    parser.add_argument("--mod-powers", nargs=2, type=int, metavar=("BASE", "MODULUS"))
    parser.add_argument("--strategy", choices=("binary", "fused", "heap", "best", "safe",
                                               "hybrid", "hybrid_safe", "snow", "snow_safe"), default="binary")
    parser.add_argument("--lucas-base", type=int, help="仅检查所给因子的 Lucas 条件，模数为 m+1")
    args = parser.parse_args()
    try:
        chain = build_chain(args.m, args.factors, strategy=args.strategy)
        result = {
            "exponents": chain.exponents,
            "parents": chain.parents,
            "m_index": chain.m_index,
            "quotient_indices": dict(chain.quotient_indices),
            "additions": len(chain.parents),
            "bound": 4 * args.m.bit_length() * (len(chain.quotient_indices).bit_length() + 1),
        }
        if args.strategy != "binary":
            result["lower_bound"] = chain_lower_bound(args.m, args.factors)
            result["squarings"] = chain.squarings
            result["other_multiplications"] = len(chain.parents) - chain.squarings
            result["bound"] = operation_bound(args.m, args.factors, args.strategy)
        if args.lucas_base is not None:
            result["lucas"] = {
                "conditions_hold": chain.lucas_conditions(args.lucas_base),
                "squarings": chain.squarings - 1,
                "other_multiplications": len(chain.parents) - chain.squarings,
                "bound": operation_bound(args.m, args.factors, args.strategy) - 1,
            }
        if args.mod_powers:
            power, quotients = chain.mod_powers(*args.mod_powers)
            result["powers"] = {"m": power, "quotients": quotients}
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
