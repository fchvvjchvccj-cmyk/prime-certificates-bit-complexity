"""实测同一组 Lucas 条件。树、联合向量分桶和 OpenSSL 的口径见第五轮对照记录。"""

import argparse
import ctypes as ct
import json
import random
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations
from math import gcd, prod
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from .lucas_dictionary import _choose, _search, plan_dictionary
from .lucas_flex import LucasPlan, _cached
from .lucas_native import MontgomeryBatch
from .lucas_snowball import _windows, vector_program
from .test_lucas_flex import reference


def window_cost(x):
    """从最高窗口起算，计入从 3 起的连续奇数表和生成 2 的一次平方。"""
    def cost(w):
        g = _windows(x, w, True)
        peak = max(d for _, d in g)
        return g[-1][0] + len(g) - 1 + (peak // 2 + 1 if peak > 1 else 0)
    return min(cost(w) for w in range(1, 9))


def schedule(m, qs, kind):
    """为原生模幂生成调用列表。树的分叉按两棵子树独立求幂的滑窗估价择优。"""
    operations = []
    exps = [1]

    def power(slot, e):
        if e == 1:
            return slot
        operations.append((slot, e))
        exps.append(exps[slot] * e)
        return len(operations)

    @lru_cache(None)
    def cost(part):
        return window_cost(prod(part))

    @lru_cache(None)
    def split(part):
        if len(part) == 1:
            return 0, (), ()
        options = []
        for k in range(len(part) - 1):
            for other in combinations(part[1:], k):
                left = (part[0], *other)
                right = tuple(q for q in part if q not in left)
                options.append((cost(left) + cost(right) + split(left)[0] + split(right)[0],
                                left, right))
        return min(options)

    slots = {}
    branches = {}
    if kind == "heap":
        heap = [(q, (q,)) for q in qs]
        while len(heap) > 1:
            x, left = heappop(heap)
            y, right = heappop(heap)
            part = tuple(sorted(left + right))
            branches[part] = left, right
            heappush(heap, (x * y, part))

    def tree(slot, part):
        if len(part) == 1:
            slots[part[0]] = slot
            return
        if kind == "balanced":
            left, right = part[::2], part[1::2]
        elif kind == "heap":
            left, right = branches[part]
        else:
            _, left, right = split(part)
        tree(power(slot, prod(right)), left)
        tree(power(slot, prod(left)), right)

    root = 0 if kind == "direct" else power(0, m // prod(qs))
    if kind == "direct":
        slots = {q: power(0, m // q) for q in qs}
    else:
        tree(root, qs)
    assert [exps[slots[q]] for q in qs] == [m // q for q in qs]
    return operations, [slots[q] for q in qs]


class OpenSSL:
    def __init__(self, library, n, qs, kind):
        ops, slots = schedule(n - 1, qs, kind)
        self.n, self.k, self.t = n, len(qs), len(ops)
        self.size = (n.bit_length() + 7) // 8
        self.mod = n.to_bytes(self.size, "big")
        self.inputs = (ct.c_int * self.t)(*(i for i, _ in ops))
        self.powers = b"".join(e.to_bytes(self.size, "big") for _, e in ops)
        self.outputs = (ct.c_int * self.k)(*slots)
        self.call = ct.CDLL(library).compare_batch
        ip = ct.POINTER(ct.c_int)
        self.call.argtypes = [ct.c_char_p, ct.c_int, ct.c_char_p, ct.c_int, ip, ct.c_char_p,
                              ct.c_int, ip, ct.c_int, ct.POINTER(ct.c_char)]
        self.call.restype = ct.c_int

    def residues(self, bases):
        size, k = self.size, self.k
        packed = b"".join((a % self.n).to_bytes(size, "big") for a in bases)
        out = ct.create_string_buffer(size * k * len(bases))
        if not self.call(self.mod, size, packed, len(bases), self.inputs, self.powers,
                         self.t, self.outputs, k, out):
            raise ArithmeticError("OpenSSL 模幂失败")
        return [[int.from_bytes(out[j:j+size], "big") for j in range(i, i+k*size, size)]
                for i in range(0, len(out), size*k)]

    def check(self, bases):
        return [v[0] == self.n - 1 and all(gcd(x-1, self.n) == 1 for x in v[1:])
                for v in self.residues(bases)]


def vector_tree(m, qs):
    """在自选二叉树的每个节点比较整体联合分桶与递归分桶，目标始终为固定商。"""
    ops, slots = schedule(m, qs, "tree")
    # 还原每个分叉的局部目标。根节点之外的指数 1 已在调用列表中省略。
    children = {}
    for child, (parent, e) in enumerate(ops, 1):
        children.setdefault(parent, []).append((child, e))
    leaves = dict(zip(slots, qs))

    def joint(targets):
        return min((vector_program(targets, w)
                    for w in range(1, min(8, 12 // len(targets)) + 1)), key=len)

    def lift(code, scale):
        return {e * scale: (x * scale, y * scale) for e, (x, y) in code.items()}

    def solve(node):
        if node in leaves:
            return {}, (leaves[node],)
        kids = children[node]
        code = joint(tuple(e for _, e in kids))
        part = ()
        for child, e in kids:
            below, branch = solve(child)
            part += branch
            code.update(lift(below, e))
        if len(kids) > 1 and len(part) > 2:
            flat = joint(tuple(prod(part) // q for q in part))
            if len(flat) < len(code):
                code = flat
        return code, part

    code, _ = solve(0)
    used = {1, *(m // q for q in qs)}
    for e in sorted(code, reverse=True):
        if e in used:
            used.update(code[e])
    ordered = sorted(used)
    ix = {e: i + 1 for i, e in enumerate(ordered)}
    parents = tuple((ix[code[e][0]], ix[code[e][1]]) for e in ordered[1:])
    plan = LucasPlan(m + 1, parents, ix[m // 2],
                     tuple((q, ix[m // q], 0, 1) for q in qs[1:]))
    assert plan.verify(qs)
    return plan


def rfc_cases():
    """另测两种公开模数形状，只有一个大奇因子。"""
    lib = ct.CDLL("libcrypto.so.3")
    lib.BN_bn2binpad.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int]
    lib.BN_free.argtypes = [ct.c_void_p]
    lib.BN_free.restype = None
    for bits in (1536, 2048):
        get = getattr(lib, f"BN_get_rfc3526_prime_{bits}")
        get.argtypes = [ct.c_void_p]
        get.restype = ct.c_void_p
        p = get(None)
        if not p:
            raise ArithmeticError("读取公开模数失败")
        buf = ct.create_string_buffer(bits // 8)
        try:
            assert lib.BN_bn2binpad(p, buf, len(buf)) == len(buf)
        finally:
            lib.BN_free(p)
        n = int.from_bytes(buf.raw, "big")
        qs = (2, n // 2)
        yield n, qs, next(a for a in range(2, 100) if reference(n - 1, qs, a))


def compare(n, qs, a, library, repeats=7):
    qs = tuple(sorted(qs))
    assert 2 <= len(qs) <= 8 and reference(n-1, qs, a)
    bases = [a + i for i in range(8)]
    expected = [reference(n-1, qs, x) for x in bases]
    methods, prep, counts = {}, {}, {}
    def clear():
        _choose.cache_clear()
        _search.cache_clear()
        _cached.cache_clear()

    def build(k):
        if k in ("direct", "balanced", "heap", "tree"):
            return OpenSSL(library, n, qs, k)
        plan = vector_tree(n-1, qs) if k == "vector" else plan_dictionary(n-1, qs, mode=k)
        return MontgomeryBatch(plan, library)

    for k in ("direct", "balanced", "heap", "tree", "vector", "quick", "compact"):
        clear()
        start = perf_counter_ns()
        methods[k] = build(k)
        prep[k] = (perf_counter_ns() - start) / 1e6
        if isinstance(methods[k], OpenSSL):
            xs = [0, -1, a]
            assert methods[k].residues(xs) == [[pow(x, (n-1) // q, n) for q in qs] for x in xs]
        else:
            counts[k] = methods[k].plan.counts
        assert methods[k].check(bases) == expected
    times = {}
    rng = random.Random(n)
    for size in (1, 8):
        samples = {k: [] for k in methods}
        keys = list(methods)
        for _ in range(repeats):
            rng.shuffle(keys)
            for k in keys:
                start = perf_counter_ns()
                got = methods[k].check(bases[:size])
                samples[k].append((perf_counter_ns() - start) / 1e6)
                assert got == expected[:size]
        times[str(size)] = {k: median(v) for k, v in samples.items()}
    # 对低准备成本方案另做端到端计时。清空计划缓存，保持进程和动态库已加载。
    cold = {}
    for size in (1, 8):
        keys = ["direct", "balanced", "heap", "quick"]
        samples = {k: [] for k in keys}
        for _ in range(3):
            rng.shuffle(keys)
            for k in keys:
                clear()
                start = perf_counter_ns()
                got = build(k).check(bases[:size])
                samples[k].append((perf_counter_ns() - start) / 1e6)
                assert got == expected[:size]
        cold[str(size)] = {k: median(v) for k, v in samples.items()}
    return dict(bits=n.bit_length(), factors=len(qs), counts=counts, prep=prep,
                replay=times, cold=cold)


def summarize(tag, rows):
    result = {"group": tag, "cases": len(rows)}
    for k in rows[0]["prep"]:
        prep = sum(r["prep"][k] for r in rows)
        first = sum(r["replay"]["1"][k] for r in rows)
        batch = sum(r["replay"]["8"][k] for r in rows)
        count = sum(sum(r["counts"][k]) for r in rows) if k in rows[0]["counts"] else None
        cold = [round(sum(r["cold"][s][k] for r in rows), 3) for s in ("1", "8")
                if k in rows[0]["cold"]["1"]]
        result[k] = [count, *(round(x, 3) for x in (prep, first, batch)), *cold]
    print(json.dumps(result), flush=True)


def reuse(n, qs, a, library):
    """同一模数首次构链并验证 64 个不同底数，不沿用已有计划。"""
    qs = tuple(sorted(qs))
    bases = list(range(a, a + 64))
    expected = [reference(n-1, qs, x) for x in bases]
    samples = {"heap": [], "quick": []}
    keys = list(samples)
    rng = random.Random(n)
    for _ in range(3):
        rng.shuffle(keys)
        for k in keys:
            _choose.cache_clear()
            _search.cache_clear()
            _cached.cache_clear()
            start = perf_counter_ns()
            if k == "heap":
                result = OpenSSL(library, n, qs, k).check(bases)
            else:
                result = MontgomeryBatch(plan_dictionary(n-1, qs, mode=k), library).check(bases)
            samples[k].append((perf_counter_ns() - start) / 1e6)
            assert result == expected
    return {k: median(v) for k, v in samples.items()}


def summarize_reuse(tag, rows):
    print(json.dumps(dict(group=tag, cases=len(rows),
                          heap=sum(r["heap"] for r in rows),
                          quick=sum(r["quick"] for r in rows),
                          wins=sum(r["quick"] < r["heap"] for r in rows))), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("必须启用断言")
    parser = argparse.ArgumentParser()
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--reuse", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    measure, report = (reuse, summarize_reuse) if args.reuse else (compare, summarize)
    rows = []
    for tag in (256, 384, 512, 768, 1024, 1536, 2048, "rfc"):
        path = args.output / (f"reuse-{tag}.json" if args.reuse else f"{tag}.json")
        if not path.exists():
            cases = rfc_cases() if tag == "rfc" else json.loads((args.inputs / f"{tag}.json").read_text())
            group = [measure(n, qs, a, str(args.library.resolve())) for n, qs, a in cases]
            path.with_suffix(".tmp").write_text(json.dumps(group))
            path.with_suffix(".tmp").replace(path)
        group = json.loads(path.read_text())
        report(tag, group)
        if tag != "rfc":
            rows.extend(group)
    report("all28", rows)
