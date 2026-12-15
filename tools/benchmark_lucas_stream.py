"""在相同模数、因子、底数上测构链、单独重放和端到端耗时。"""

import argparse
import json
import random
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from .benchmark_lucas_compare import OpenSSL, rfc_cases
from .lucas_dictionary import _choose, _search, plan_dictionary
from .lucas_flex import _cached
from .lucas_native import MontgomeryBatch
from .lucas_stream import StreamPlan, _library
from .test_lucas_flex import reference


def compare(n, factors, a, library, repeats):
    qs = tuple(sorted(factors))
    bases = list(range(a, a+8))
    expected = [reference(n-1, qs, x) for x in bases]
    if not expected[0]:
        raise ValueError("首个底数应通过原判据")

    def build(k):
        if k == "quick":
            return MontgomeryBatch(plan_dictionary(n-1, qs, mode="quick"), library)
        if k == "heap":
            return OpenSSL(library, n, qs, "heap")
        return StreamPlan(n-1, qs, library)

    methods = ("heap", "quick", "stream")
    warm = {k: build(k) for k in methods}
    p = warm["stream"]
    if not p.export().verify(qs) or p.counts != p.export().counts:
        raise ArithmeticError("导出的逻辑链无效")
    if p.residues(bases) != [[pow(x, e, n) for e in p.expected] for x in bases]:
        raise ArithmeticError("原生输出与独立求幂不符")
    row = dict(bits=n.bit_length(), pair=qs[-2].bit_length() > n.bit_length()//4,
               regs=p.regs, fallback=p.fallback, stream=p.counts, quick=warm["quick"].plan.counts)
    samples = {k: {name: [] for name in ("prep", "warm1", "warm8", "full1", "full8")}
               for k in methods}
    # 附加试验单独清空动态库绑定，避免把绑定复用误记为构链算法收益。
    samples["stream"]["rebind"] = []
    order = [(k, stage) for k in methods for stage in samples[k]]
    rng = random.Random(n)
    for _ in range(repeats):
        rng.shuffle(order)
        for k, stage in order:
            _choose.cache_clear()
            _search.cache_clear()
            _cached.cache_clear()
            if stage == "rebind":
                _library.cache_clear()
            batch = bases[:1] if stage.endswith("1") else bases
            plan = warm[k] if stage.startswith("warm") else None
            actual = None
            start = perf_counter_ns()
            if plan is None:
                plan = build(k)
            if stage not in ("prep", "rebind"):
                actual = plan.check(batch)
            samples[k][stage].append(perf_counter_ns() - start)
            if actual is not None and actual != expected[:len(batch)]:
                raise ArithmeticError(f"{k} 验证结果不一致")
            del plan
    row["ns"] = samples
    return row


def summary(label, rows):
    print(label, "样本", len(rows), "回退", sum(r["fallback"] for r in rows),
          "槽位最大值", max(r["regs"] for r in rows))
    for k in ("heap", "quick", "stream"):
        count = [sum(r[k][j] for r in rows) for j in range(2)] if k != "heap" else None
        times = {stage: round(sum(median(r["ns"][k][stage]) for r in rows) / 1e6, 3)
                 for stage in rows[0]["ns"][k]}
        print(k, count, times)
    for k in ("heap", "quick"):
        print("stream 快于", k, {s: sum(median(r["ns"]["stream"][s]) < median(r["ns"][k][s])
                                     for r in rows) for s in rows[0]["ns"][k]})
    print("步数减少、相等、增加", [sum((sum(r["stream"]) > sum(r["quick"])) -
                                 (sum(r["stream"]) < sum(r["quick"])) == d for r in rows)
                              for d in (-1, 0, 1)])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=7)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("重复次数必须为正")
    lib = str(args.library.resolve(strict=True))
    args.output.mkdir(parents=True, exist_ok=True)

    def run(tag, cases):
        rows = [compare(n, qs, a, lib, args.repeats) for n, qs, a in cases]
        tmp = args.output / f"{tag}.tmp"
        tmp.write_text(json.dumps(rows), encoding="utf-8")
        tmp.replace(args.output / f"{tag}.json")
        print("完成", tag, flush=True)
        return rows

    main_rows = []
    for bits in (256, 384, 512, 768, 1024, 1536, 2048):
        data = json.loads((args.inputs / f"{bits}.json").read_text(encoding="utf-8"))
        main_rows.extend(run(bits, data))
    summary("主样本", main_rows)
    summary("两个大因子", [r for r in main_rows if r["pair"]])
    summary("重复小因子", [r for r in main_rows if not r["pair"]])
    summary("RFC3526", run("rfc", rfc_cases()))


if __name__ == "__main__":
    main()
