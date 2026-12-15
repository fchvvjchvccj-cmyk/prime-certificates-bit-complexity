"""比较完整的计划准备、八底数重放与链长。开发样本和新增样本分别统计。"""

import argparse
import json
import random
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from .benchmark_lucas_shared import large_cases
from .lucas_dictionary import _choose, _search, plan_dictionary
from .lucas_flex import _cached, flex_bound
from .lucas_native import MontgomeryBatch
from .lucas_stream import StreamPlan, _library
from .test_lucas_flex import reference

GROUPS = {"input": (256, 384, 512, 768, 1024, 1536, 2048),
          "extra": (320, 448, 640, 896, 1152)}
METHODS = ("compact", "stream", "dense")


def measure(n, qs, a, library, repeats):
    m = n-1
    bases = list(range(a, a+8))
    expected = [reference(m, qs, b) for b in bases]
    if not expected[0]:
        raise ValueError("样本见证未通过独立判据")
    rng = random.Random(n)
    row = {k: dict(prep=[], replay=[], full=[]) for k in METHODS}
    for _ in range(repeats):
        for k in rng.sample(METHODS, len(METHODS)):
            _cached.cache_clear()
            _choose.cache_clear()
            _search.cache_clear()
            start = perf_counter_ns()
            if k == "compact":
                plan = plan_dictionary(m, qs, mode="compact")
                batch = MontgomeryBatch(plan, library)
            else:
                batch = StreamPlan(m, qs, library, compact=k == "dense")
            ready = perf_counter_ns()
            answers = batch.check(bases)
            end = perf_counter_ns()
            if answers != expected:
                raise ArithmeticError("批量重放结果与原判据不一致")
            if k != "compact":
                plan = batch.export()
                if batch.counts != plan.counts or batch.steps > flex_bound(m, qs, "fast"):
                    raise ArithmeticError("指令计数或上界核对失败")
                if not row[k]["prep"]:
                    if batch.residues(bases) != [[pow(b, e, n) for e in batch.expected] for b in bases]:
                        raise ArithmeticError("原生槽位输出与独立模幂不符")
                row[k].update(fallback=batch.fallback, regs=batch.regs, variant=batch.variant)
            if not plan.verify(qs) or row[k].get("counts", plan.counts) != plan.counts:
                raise ArithmeticError("指数核对失败或构链不稳定")
            row[k]["counts"] = plan.counts
            row[k]["prep"].append(ready-start)
            row[k]["replay"].append(end-ready)
            row[k]["full"].append(end-start)
            del plan, batch
    return row


def report(group, rows):
    print(group, len(rows), "紧凑候选获选", sum(r["dense"]["variant"] for r in rows),
          "回退", sum(r["dense"]["fallback"] for r in rows))
    for k in METHODS:
        s, m = (sum(r[k]["counts"][j] for r in rows) for j in range(2))
        times = {stage: sum(median(r[k][stage]) for r in rows) for stage in ("prep", "replay", "full")}
        delta = [sum(r[k]["counts"])-sum(r["dense"]["counts"]) for r in rows]
        print(k, (s, m), s+m, "纳秒", times, "新链缩短、相等、增加",
              (sum(d > 0 for d in delta), delta.count(0), sum(d < 0 for d in delta)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("重复次数必须为正")
    lib = str(args.library.resolve(strict=True))
    _library(lib)
    args.output.mkdir(parents=True, exist_ok=False)
    for group, sizes in GROUPS.items():
        rows = []
        for bits in sizes:
            path = Path(group) / f"{bits}.json"
            if path.is_file():
                cases = json.loads(path.read_text(encoding="utf-8"))
            else:
                cases = list(large_cases(bits))
                (args.output / f"cases-{bits}.json").write_text(json.dumps(cases), encoding="utf-8")
            data = [measure(n, qs, a, lib, args.repeats) for n, qs, a in cases]
            tmp = args.output / f"{bits}.tmp"
            tmp.write_text(json.dumps(data), encoding="utf-8")
            tmp.replace(args.output / f"{bits}.json")
            print("完成", bits, len(data), flush=True)
            rows.extend(data)
        report(group, rows)


if __name__ == "__main__":
    main()
