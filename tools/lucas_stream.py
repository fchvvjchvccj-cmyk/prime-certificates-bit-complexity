"""原生构链与槽位复用。只接收公开数据，不提供恒定时间保证。"""

import ctypes as ct
from functools import lru_cache
from math import gcd, prod
from pathlib import Path

from .lucas_barrier import match_star
from .lucas_flex import LucasPlan, _existing, _inputs, _pair, flex_bound, plan_lucas
from .lucas_snowball import _odd_program
from .lucas_shared_powers import build_chain


def gap_plan(k, r=0, *, both=True):
    """同时检验互补的两个奇因子。它们允许为合数，未必构成完整素性证书。"""
    if k < 1 or r < 0:
        raise ValueError("k 必须为正，r 必须非负")
    x = 1 << k
    d, q = x*x - x + 1, x*x + x + 1
    height = r + 4*k
    steps = tuple((j, j) for j in range(1, height+1)) + (
        (r+2*k+1, r+1), (height+1, height+2))
    tests = ((d, r+3*k+1, r+1, -1), (q, height+2, r+k+1, -1))
    return LucasPlan((d*q << (r+1)) + 1, steps, height+3, tests if both else tests[1:])


def prime_pair_plan(r):
    """生成 LucasPrimePair.upper 的最短链，涵盖 2、17、19 全部素因子。"""
    if r < 0:
        raise ValueError("缩放指数必须非负")
    steps = tuple((i, i) for i in range(1, r+2)) + (
        (r+2, r+1), (r+3, r+2)) + tuple((i, i) for i in range(r+4, r+10)) + (
        (r+10, r+3),)
    tests = ((17, r+6, r+1, -1), (19, r+6, r+3, -1))
    return LucasPlan((646 << r)+1, steps, r+11, tests)


@lru_cache(maxsize=4)
def _library(path):
    lib = ct.CDLL(str(Path(path).resolve(strict=True)))
    i, p, buf = ct.c_int, ct.POINTER(ct.c_int), ct.c_char_p
    lib.lucas_compile.argtypes = [i, i, p, buf, i, p, p, p]
    if hasattr(lib, "lucas_compact"):
        lib.lucas_compact.argtypes = lib.lucas_compile.argtypes
    lib.lucas_lower.argtypes = [i, p, i, p, p, p]
    lib.lucas_stream.argtypes = [i, i, buf, buf, i, i, p, i, i, p, ct.POINTER(ct.c_char)]
    return lib


def _blocks(h, odd):
    """前项下标为块起点，后项为倍率。下标 0 表示底数。"""
    src, exps, outputs = [], [], {}

    def scale(slot, e):
        if e == 1:
            return slot
        src.append(slot)
        exps.append(e)
        return len(src)

    root = scale(0, h // prod(odd))
    tail = odd
    if len(odd) >= 2 and odd[-2].bit_length() >= 12:
        p, q = odd[-1], odd[-2]
        tail = odd[:-2]
        s = prod(tail)
        rp = scale(root, p)
        outputs[p] = scale(root, q*s)
        root = scale(rp, q)
        outputs[q] = scale(rp, s)
    if tail:
        s = prod(tail)
        for q in tail:
            outputs[q] = scale(root, s // q)
        root = scale(outputs[tail[0]], tail[0])
    return src, exps, [root, *(outputs[q] for q in odd)]


def _residual(p, d, prime, height):
    """从另一条平方链借用 p·2^i。以余数的位长和位重筛选，最后核验互素性。"""
    if d <= 1 or height < 1:
        return []
    best = []
    y = p % d
    for i in range(1, min(height, 2048)+1):
        y *= 2
        if y < d:
            continue
        y -= d
        if not y:
            break
        score = 8*max(p.bit_length(), y.bit_length()) + y.bit_count()
        if len(best) < 6 or score < best[-1][0]:
            j = (p << i) // d
            if gcd(j, prime) == 1:
                best.append((score, i, y, (-1 if j % 2 else 1)))
                best.sort()
                del best[6:]
    return best


def _complete(code, s, odd, shared):
    """按商的降序补全判据。对已有指数和一次加法可得的指数按余数配对。"""
    for q in odd:
        d = s // q
        known = [0, 1, *code]
        seen = {}
        found = False
        for x in known:
            b = seen.setdefault(x % d, x)
            if b != x and gcd(abs(x-b)//d, q) == 1:
                found = True
                break
        if found:
            continue
        # 优先只新增一个幂。若需两个幂，在两两和之间找同余碰撞。
        extra, waiting = {}, None
        for i, x in enumerate(known[1:], 1):
            for y in known[1:i+1]:
                z = x+y
                if z in code or z >= s:
                    continue
                rem = z % d
                if rem in seen and gcd(abs(z-seen[rem])//d, q) == 1:
                    code[z] = x, y
                    found = True
                    break
                if waiting is None:
                    if rem not in extra:
                        extra[rem] = z, x, y
                    elif gcd(abs(z-extra[rem][0])//d, q) == 1:
                        waiting = extra[rem], (z, x, y)
            if found:
                break
        if not found:
            if waiting is None:
                todo = [d]
                while todo:
                    z = todo.pop()
                    if z != 1 and z not in code:
                        code[z] = shared[z]
                        todo.extend(shared[z])
                continue
            for z, x, y in waiting:
                code[z] = x, y
    used = {0, 1}

    def include(v):
        if v not in used:
            used.add(v)
            a, b = code[v]
            include(a)
            include(b)

    include(s)
    tests = []
    for q in odd:
        hit = _pair(used, s, q, True) or _pair({0, 1, *code}, s, q, True)
        if not hit:
            return None
        x, y, sign = hit
        include(x)
        include(y)
        tests.append((q, x, y, sign))
    order = sorted(used)
    ix = {v: i for i, v in enumerate(order)}
    steps = tuple((ix[code[v][0]], ix[code[v][1]]) for v in order[2:])
    return LucasPlan(2*s+1, steps, ix[s],
                     tuple((q, ix[x], ix[y], sign) for q, x, y, sign in tests))


def _small_tail(odd):
    """只在最多 32 位的局部指数上枚举，剔除已有指数差能覆盖的商幂。"""
    s = prod(odd)
    best = plan_lucas(2*s, (2, *odd), mode="compact")
    shared = _odd_program(tuple(s // q for q in odd))
    for p in (*odd, 1):
        base = s // p
        single = _odd_program((base,))
        end = {base*d: (base*i, base*j) for d, (i, j) in _odd_program((p,)).items()}
        plan = _complete(single | end, s, odd, shared)
        if plan and len(plan.parents) < len(best.parents):
            best = plan
    return best


def _variant(plan, h, cap):
    """构造紧凑模式的第二个候选。大因子分支交叉取余，小因子用独立的局部链。"""
    odd = plan.odd
    pair = len(odd) >= 2 and odd[-2].bit_length() >= 12
    tail = odd[:-2] if pair else odd
    s = prod(tail)
    if s.bit_length() > 32 or (not pair and len(odd) < 2):
        return None
    src, exps, factors, targets = [], [], [1], {}

    def scale(slot, e):
        if e == 1:
            return slot
        src.append(slot)
        exps.append(e)
        factors.append(factors[slot]*e)
        return len(src)

    root = scale(0, h // prod(odd))
    choices = [exps]
    replace_at = None
    if pair:
        p, q = odd[-1], odd[-2]
        rp = scale(root, p)
        height = q.bit_length()-8
        trial = _residual(p, q*s, p, height)
        small = _residual(1, s, q, height)
        a = trial[0] if trial else None
        b = small[0] if small else None
        low = scale(root, a[2] if a else q*s)
        root = scale(rp, q)
        if a:
            targets[p] = scale(rp, 1 << a[1]), low, a[3]
        else:
            targets[p] = low, None, -1
        if a and a[2] > 1:
            replace_at = (low, targets[p][0], p, factors[src[low-1]], factors[rp])
        if b:
            targets[q] = scale(rp, 1 << b[1]), scale(rp, b[2]), b[3]
        else:
            targets[q] = scale(rp, s), None, -1
        if replace_at:
            choices = []
            for _, shift, v, _ in trial:
                if v == 1:
                    continue
                candidate = exps.copy()
                candidate[low-1] = v
                candidate[targets[p][0]-1] = 1 << shift
                choices.append(candidate)
    elif root and exps[0].bit_length() > 64:
        # 重复因子分段。只试较短的整幂，按实际构链长度决定是否选用。
        total = exps[0]
        for q in odd:
            t = q
            while t.bit_length() <= 32 and total % t == 0:
                choices.append([total // t, t])
                t *= q
    if not src or len(src) > 16:
        return None
    local = _small_tail(tail) if tail else None
    extra = len(local.parents) if local else 0
    if cap <= extra:
        return None
    winner = None
    for candidate in choices:
        links = src if pair else list(range(len(candidate)))
        parents = (ct.c_int * (2*cap))()
        slots = (ct.c_int * (len(links)+1))()
        squares = ct.c_int()
        packed = b"".join(e.to_bytes(plan.size, "little") for e in candidate)
        n = plan.lib.lucas_compact(plan.size, len(links), (ct.c_int * len(links))(*links), packed,
                                   cap-extra, parents, slots, ct.byref(squares))
        if n >= 0:
            winner = n, parents, slots, squares, candidate
            cap = n+extra-1
    if not winner:
        return None
    n, parents, slots, squares, chosen = winner
    if replace_at:
        low, high, p, f, g = replace_at
        factors[low], factors[high] = f*chosen[low-1], g*chosen[high-1]
        j = (factors[high]-factors[low]) // (h//p)
        targets[p] = high, low, -1 if j % 2 else 1
    if not pair:
        root = len(chosen)
        factors = [1] + [prod(chosen[:j+1]) for j in range(root)]
    tests = {}
    for q, (i, b, sign) in targets.items():
        tests[q] = slots[i], slots[b] if b is not None else 0, sign, factors[i], (
            factors[b] if b is not None else 0)
    half = slots[root]
    if local:
        reg, val = [0, half], [0, factors[root]]
        for i, j in local.parents:
            parents[2*n], parents[2*n+1] = reg[i], reg[j]
            squares.value += int(i == j)
            n += 1
            reg.append(n+1)
            val.append(val[i]+val[j])
        half = reg[local.half]
        for q, i, b, sign in local.tests:
            tests[q] = reg[i], reg[b], sign, val[i], val[b]
    # 只检查少数输出指数，随后由重放器独立检查每个槽位的实际值。
    indices, expected, signs, shifts = [half], [h], [], []
    for q in odd:
        i, _, sign, a, b = tests[q]
        j, rem = divmod(a-b, h//q)
        if rem or j <= 0 or gcd(j, q) != 1 or sign != (-1 if j % 2 else 1):
            raise ArithmeticError("平移代表元无效")
        indices.append(i)
        expected.append(a)
        signs.append(sign)
    for q in odd:
        b = tests[q][1]
        shifts.append(len(indices) if b else 0)
        if b:
            indices.append(b)
            expected.append(tests[q][4])
    return n, parents, squares.value, indices, tuple(expected), tuple(signs), tuple(shifts)


class StreamPlan:
    """构造后立即用精确整数加法验证目标指数，后续可重放多个底数。"""

    def __init__(self, m, factors, library, *, compact=False, use_star=True):
        qs, self.odd = _inputs(m, factors)
        self.n = m + 1
        self.size = (self.n.bit_length() + 7) // 8
        if self.size > 2048 or len(qs) > 7:
            raise ValueError("原生快速路径最多支持 16384 位模数与 6 个奇因子")
        self.mod = self.n.to_bytes(self.size, "big")
        self.lib = _library(library)
        if compact and not hasattr(self.lib, "lucas_compact"):
            raise ValueError("紧凑模式需要重新编译含 lucas_compact 的动态库")
        h = m // 2
        src, exps, dest = _blocks(h, self.odd)
        cap = min(131072, flex_bound(m, qs, "fast"))
        self.expected = (h, *(h // q for q in self.odd))
        self.gap = False
        self.pair = self.odd == (17, 19) and (h // 323).bit_count() == 1
        if h.bit_count() == 3:
            r = (h & -h).bit_length()-1
            k = (h.bit_length()-1-r) // 4
            x = 1 << k
            d, q = x*x - x + 1, x*x + x + 1
            self.gap = (k > 0 and self.odd in ((q,), (d, q))
                        and h == d*q << r and r+4*k+2 <= cap)
        self.parents = (ct.c_int * (2 * cap))()
        self.steps = 0
        self.signs = (-1,) * len(self.odd)
        self.shifts = (0,) * len(self.odd)
        self.fallback = False
        squares = ct.c_int()
        slots = (ct.c_int * (len(src)+1))(1)
        if src and not (self.gap or self.pair):
            packed = b"".join(e.to_bytes(self.size, "little") for e in exps)
            compile_plan = self.lib.lucas_compact if compact else self.lib.lucas_compile
            self.steps = compile_plan(
                self.size, len(src), (ct.c_int * len(src))(*src), packed,
                cap, self.parents, slots, ct.byref(squares))
        if self.pair or self.gap:
            # 两个互素检验共用半指数的所有中间幂，尾部各列保存平移项。
            if self.pair:
                u = h // 323
                base = prime_pair_plan(u.bit_length()-1)
                self.expected = (h, 20*u, 20*u, u, 3*u)
            else:
                base = gap_plan(k, r, both=len(self.odd) == 2)
                left = (x**3 << r, (x*x+1) << r)
                right = (1 << r, x << r)
                self.expected = (h, *left[-len(self.odd):], *right[-len(self.odd):])
            self.steps = len(base.parents)
            if self.steps > cap:
                raise ArithmeticError("专用链超过构链预算")
            self.parents[:2*self.steps] = [i for pair in base.parents for i in pair]
            squares.value = base.counts[0]
            self.indices = [base.half, *(i for _, i, _, _ in base.tests),
                            *(b for _, _, b, _ in base.tests)]
            self.shifts = tuple(range(1+len(self.odd), 1+2*len(self.odd)))
        elif self.steps < 0:
            # 超预算时沿用堆方案，兼容其原商目标和半商目标。
            base = min(_existing(build_chain(m, qs, strategy="heap"), h, self.odd, 2),
                       _existing(build_chain(h, self.odd, strategy="heap"), h, self.odd, 1),
                       key=lambda p: len(p.parents))
            self.fallback = True
            self.steps = len(base.parents)
            if self.steps > cap:
                raise ArithmeticError("超出原生接口可重放的计划范围")
            self.parents = (ct.c_int * (2*self.steps))(*(i for pair in base.parents for i in pair))
            squares.value = base.counts[0]
            self.signs = tuple(s for _, _, _, s in base.tests)
            self.expected = (h, *((h if s == -1 else m) // q for q, _, _, s in base.tests))
            self.indices = [base.half, *(i for _, i, _, _ in base.tests)]
        else:
            self.indices = [slots[j] for j in dest]
        self.variant = False
        if compact and not (self.gap or self.pair or self.fallback) and self.steps > 1:
            candidate = _variant(self, h, self.steps-1)
            if candidate:
                (self.steps, self.parents, squares.value, self.indices,
                 self.expected, self.signs, self.shifts) = candidate
                self.variant = True
        self.star = False
        special = match_star(h, self.odd) if use_star else None
        if special and (len(special.parents), special.counts[1]) < (
                self.steps, self.steps-squares.value):
            # 同步更换所有输出和符号，沿用槽位分配及精确指数复核。
            self.star = True
            self.variant = self.fallback = False
            self.steps = len(special.parents)
            self.parents[:2*self.steps] = [i for pair in special.parents for i in pair]
            squares.value = special.counts[0]
            self.indices = [special.half, special.tests[0][1]]
            self.expected = (h, h//3)
            self.signs = (-1,) * len(self.odd)
            self.shifts = (0,)
            if len(self.odd) == 2:
                u = h & -h
                self.indices.extend(special.tests[1][1:3])
                self.expected += (4*u, u)
                self.shifts = (0, 3)
        self.counts = squares.value, self.steps - squares.value
        self.width = len(self.indices)
        self.ops = (ct.c_int * (3*self.steps))()
        self.outputs = (ct.c_int * self.width)()
        self.regs = self.lib.lucas_lower(self.steps, self.parents, self.width,
                                         (ct.c_int * self.width)(*self.indices),
                                         self.ops, self.outputs)
        if self.regs < 1 or self._run(b"", 1, True) != b"".join(
                e.to_bytes(self.size, "big") for e in self.expected):
            raise ArithmeticError("槽位计划未通过精确指数检查")

    def export(self):
        """按需导出逻辑下标，供 Python 独立核查。"""
        steps = tuple(zip(self.parents[:2*self.steps:2], self.parents[1:2*self.steps:2]))
        tests = tuple((q, i, self.indices[b] if b else 0, s)
                      for q, i, b, s in zip(self.odd, self.indices[1:], self.shifts, self.signs))
        return LucasPlan(self.n, steps, self.indices[0], tests)

    def _run(self, packed, count, verify):
        out = ct.create_string_buffer(count * self.width * self.size)
        if not self.lib.lucas_stream(verify, self.size, self.mod, packed, count, self.steps,
                                    self.ops, self.regs, self.width, self.outputs, out):
            raise ArithmeticError("原生重放失败")
        return out.raw

    def residues(self, bases):
        size = self.size
        packed = b"".join((a % self.n).to_bytes(size, "big") for a in bases)
        count = len(packed) // size
        if not count:
            return []
        if count > 2**31 - 1:
            raise OverflowError("批次过大")
        raw = self._run(packed, count, False)
        stride = self.width * size
        return [[int.from_bytes(raw[i:i+size], "big") for i in range(j, j+stride, size)]
                for j in range(0, len(raw), stride)]

    def check(self, bases):
        return [row[0] == self.n - 1 and all(gcd(x-s*(row[b] if b else 1), self.n) == 1
                for x, b, s in zip(row[1:], self.shifts, self.signs)) for row in self.residues(bases)]
