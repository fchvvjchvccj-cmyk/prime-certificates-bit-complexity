"""Lucas 条件专用链。底数与构链无关，完整求幂仍使用 build_chain。"""

from dataclasses import dataclass
from functools import lru_cache
from math import gcd, prod

if __package__:
    from .lucas_shared_powers import _beam, _gap_cost, build_chain, operation_bound
    from .lucas_snowball import _odd_program
else:
    from lucas_shared_powers import _beam, _gap_cost, build_chain, operation_bound
    from lucas_snowball import _odd_program


@dataclass(frozen=True)
class LucasPlan:
    """下标 0 为常数 1，下标 1 为底数。检验记录依次为因子、较大与较小指数的下标、符号。"""

    modulus: int
    parents: tuple[tuple[int, int], ...]
    half: int
    tests: tuple[tuple[int, int, int, int], ...]

    @property
    def counts(self):
        s = sum(i == j for i, j in self.parents)
        return s, len(self.parents) - s

    def verify(self, factors):
        """只检查整数下标和指数关系，不做模幂。"""
        m = self.modulus - 1
        _, odd = _inputs(m, factors)
        if tuple(t[0] for t in self.tests) != odd:
            return False
        exps = [0, 1]
        for i, j in self.parents:
            if not (0 < i < len(exps) and 0 < j < len(exps)):
                return False
            exps.append(exps[i] + exps[j])
        if not (1 <= self.half < len(exps) and exps[self.half] == m // 2):
            return False
        for q, i, b, sign in self.tests:
            if not (0 <= b < len(exps) and 0 < i < len(exps)):
                return False
            j, r = divmod(exps[i] - exps[b], m // 2 // q)
            if j <= 0 or r or gcd(j, q) != 1 or sign != (-1 if j % 2 else 1):
                return False
        return True

    def check(self, base):
        """按计划完整重放一次。两个已有幂只做加减与互素检验。"""
        n = self.modulus
        v = [1, base % n]
        for i, j in self.parents:
            v.append(v[i] * v[j] % n)
        return v[self.half] == n - 1 and all(
            gcd(v[i] - sign * v[b], n) == 1 for _, i, b, sign in self.tests)


def _inputs(m, factors):
    qs = tuple(sorted(set(factors)))
    if (m <= 0 or not qs or qs[0] != 2 or any(q % 2 == 0 for q in qs[1:])
            or m % prod(qs)):
        raise ValueError("要求正偶数 m，因子含 2，其余为奇数，去重后的乘积整除 m")
    return qs, qs[1:]


def flex_bound(m, factors, mode="compact"):
    """包括所有预计算。分项保护模式只承诺上一轮条件链的上界。"""
    qs, odd = _inputs(m, factors)
    if mode == "safe":
        return operation_bound(m, qs, "snow") - 1
    if mode not in ("compact", "fast"):
        raise ValueError("未知模式")
    strategy = "heap" if mode == "fast" else "snow"
    return min(operation_bound(m, qs, strategy) - 1,
               operation_bound(m // 2, odd, strategy))


def _existing(chain, h, odd, multiplier):
    """直接引用固定商幂，原始 m 链只删除末次平方。"""
    slots = dict(chain.quotient_indices)
    half = chain.m_index if multiplier == 1 else slots[2]
    steps = len(chain.parents) - int(multiplier == 2)
    return LucasPlan(2 * h + 1, tuple((i + 1, j + 1) for i, j in chain.parents[:steps]),
                     half + 1, tuple((q, slots[q] + 1, 0, (-1) ** multiplier) for q in odd))


def _pair(used, h, q, shifted):
    # 相同余数给出可用的指数差。合数因子也要显式检查互素性。
    d = h // q
    seen = {}
    for x in sorted(used):
        if x >= h:
            break
        r = x % d
        if r in seen:
            b = seen[r]
            j = (x - b) // d
            if gcd(j, q) == 1:
                return x, b, -1 if j % 2 else 1
        elif shifted or x == 0:
            seen[r] = x
    return None


def _prune(code, h, odd, shifted, *, extra=None):
    """先保留 h 的祖先，再给未被覆盖的因子补充分支。"""
    used = {0, 1}

    def include(e):
        stack = [e]
        while stack:
            x = stack.pop()
            if x not in used:
                used.add(x)
                stack.extend(code[x])

    include(h)
    tests = []
    for q in odd:
        hit = _pair(used, h, q, shifted)
        if hit is None and extra is not None and extra[0] == q:
            _, x, b = extra
            j, residue = divmod(x - b, h // q)
            if (shifted and j > 0 and not residue and gcd(j, q) == 1
                    and x in code and (b == 1 or b in code)):
                include(x)
                include(b)
                hit = x, b, -1 if j % 2 else 1
        if hit is None:
            d = h // q
            for j in (1, 2, 3, 4, 5):
                if j < q and gcd(j, q) == 1 and (j * d == 1 or j * d in code):
                    include(j * d)
                    hit = j * d, 0, (-1) ** j
                    break
            else:
                return None
        tests.append((q, *hit))
    ordered = sorted(used)
    ix = {e: i for i, e in enumerate(ordered)}
    return LucasPlan(2 * h + 1, tuple((ix[code[e][0]], ix[code[e][1]]) for e in ordered[2:]),
                     ix[h], tuple((q, ix[x], ix[b], s) for q, x, b, s in tests))


def _small(h, odd, budget):
    """先尝试单目标。再对不同因子混用若干代表元，按间隔下界筛选。"""
    fixed = tuple(h // q for q in odd)
    sets = {(h,), (h, *fixed)}
    for i, q in enumerate(odd):
        rest = fixed[:i] + fixed[i+1:]
        sets.add((h, *rest))
        for j in range(2, min(q, 6)):
            if gcd(j, q) == 1:
                sets.add((h, *rest, fixed[i] * j))
    for targets in sorted(sets, key=lambda t: (len(t), t)):
        limit = budget()
        if _gap_cost(tuple(sorted({1, *targets}))) >= limit:
            continue
        code = _beam(set(targets), limit, 8)
        if code is not None:
            yield code


def plan_lucas(m, factors, *, mode="compact", weights=(1, 1)):
    """权重为平方和普通模乘的正整数成本。任何权重下都不突破对应的总步数限制。"""
    qs, _ = _inputs(m, factors)
    if mode not in ("fast", "compact", "safe"):
        raise ValueError("未知模式")
    if len(weights) != 2 or any(not isinstance(x, int) or x <= 0 for x in weights):
        raise ValueError("需要两个正整数权重")
    return _cached(m, qs, mode, tuple(weights))


@lru_cache(maxsize=64)
def _cached(m, qs, mode, weights, shifted=True):
    h, odd = m // 2, qs[1:]
    # 此族有严格的 k+5 下界。用 4r 与 r 的指数差覆盖因子 5，免去搜索。
    if (shifted and odd == (3, 5) and (h // 15).bit_count() == 1
            and mode != "safe" and weights[0] <= weights[1]):
        k = (h // 15).bit_length() - 1
        steps = tuple((i, i) for i in range(1, k + 3)) + (
            (k + 3, k + 1), (k + 4, k + 4), (k + 5, k + 4))
        plan = LucasPlan(m + 1, steps, k + 6,
                         ((3, k + 4, 0, -1), (5, k + 3, k + 1, -1)))
        if not plan.verify(qs) or len(steps) > flex_bound(m, qs, mode):
            raise ArithmeticError("特例计划超出上界或下标无效")
        return plan
    strategy = "heap" if mode == "fast" else "snow"
    full = build_chain(m, qs, strategy=strategy)
    base = _existing(full, h, odd, 2)
    cap = min(len(base.parents), flex_bound(m, qs, mode))
    s0, t0 = base.counts
    best = None
    rank = None

    def consider(c):
        nonlocal best, rank
        if c is None or len(c.parents) > cap:
            return
        s, t = c.counts
        if mode == "safe" and (s > s0 or t > t0):
            return
        score = (weights[0] * s + weights[1] * t, s + t, t)
        if rank is None or score < rank:
            best, rank = c, score

    consider(base)
    lower = (h - 1).bit_length()
    if best is None or len(best.parents) > lower:
        half = build_chain(h, odd, strategy=strategy)
        consider(_existing(half, h, odd, 1))
        if mode != "fast":
            for c in (full, half):
                ex = c.exponents
                code = {e: (ex[i], ex[j]) for e, (i, j) in zip(ex[1:], c.parents)}
                consider(_prune(code, h, odd, shifted))
            # 公共因子较大时只搜索缩小后的指数，再把每条指令放回原尺度。
            p = prod(odd)
            for scale in dict.fromkeys((1, h // p)):
                if (h // scale).bit_length() > 13 or len(best.parents) <= lower:
                    continue
                prefix = _odd_program((scale,))
                for code in _small(h // scale, odd, lambda: len(best.parents) - len(prefix)):
                    candidate = prefix.copy()
                    candidate.update({e * scale: (x * scale, y * scale)
                                      for e, (x, y) in code.items()})
                    consider(_prune(candidate, h, odd, shifted))
    if best is None or not best.verify(qs):
        raise ArithmeticError("没有通过下标、指数和预算检查的计划")
    return best
