"""第五轮对照。每个样本独立清缓存，分开报告冷构链、接口准备和批量重放。"""

import argparse
import json
from collections import Counter
from pathlib import Path

from .benchmark_lucas_flex import timed
from .benchmark_lucas_shared import large_cases, many_cases, small_cases
from .lucas_dictionary import _choose, _search, plan_dictionary
from .lucas_flex import _cached, flex_bound, plan_lucas
from .lucas_native import MontgomeryBatch
from .test_lucas_flex import reference


def cold(f):
    _cached.cache_clear()
    _search.cache_clear()
    _choose.cache_clear()
    return timed(f)


def survey(label, cases, library):
    counts = {}
    times = Counter()
    wins = Counter()
    for num, (n, factors, a) in enumerate(cases, 1):
        qs = tuple(sorted(set(factors)))
        m = n - 1
        plans = {}
        for old, new in (("fast", "quick"), ("compact", "compact"), ("safe", "safe")):
            key = "old_" + old
            plans[key], ms = cold(lambda: plan_lucas(m, qs, mode=old))
            times[key] += ms
            plans[new], ms = cold(lambda: plan_dictionary(m, qs, mode=new))
            times[new] += ms
            p, b = plans[new], plans[key]
            assert len(p.parents) <= flex_bound(m, qs, old)
            if new != "quick":
                assert len(p.parents) <= len(b.parents)
            if new == "safe":
                assert all(x <= y for x, y in zip(p.counts, b.counts))
            wins[new] += len(p.parents) < len(b.parents)
            if new == "compact":
                # 复用相同的第四轮保底链，仅改变新候选的生成方式。
                plans["fixed"] = _search(m, qs, new, (1, 1), False, False)
                plans["nocross"] = _search(m, qs, new, (1, 1), True, False)
                wins["cross"] += len(p.parents) < len(plans["nocross"].parents)
                assert len(p.parents) <= len(plans["nocross"].parents)
        expect = reference(m, qs, a)
        if isinstance(label, int):
            assert expect
        for k, plan in plans.items():
            assert plan.verify(qs) and plan.check(a) == expect
            s, t = plan.counts
            row = counts.setdefault(k, [0, 0])
            row[0] += s
            row[1] += t
        if isinstance(label, int) and library:
            xs = list(range(a, a + 8))
            expected = [reference(m, qs, x) for x in xs]
            for k in ("old_fast", "quick", "old_compact", "compact"):
                native, prep = timed(lambda: MontgomeryBatch(plans[k], library), 5)
                values, replay = timed(lambda: native.check(xs, 1), 5)
                assert values == expected
                times[k + "_prepare"] += prep
                times[k + "_eight"] += replay
    return dict(label=label, cases=num, counts=counts, shorter=dict(wins),
                ms={k: round(v, 4) for k, v in times.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--library")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for label in (256, 512, 1024, 2048, 384, 768, 1536, "many", "small"):
        path = args.output / f"{label}.json"
        if path.exists():
            print(path.read_text(), flush=True)
            continue
        if label == "small":
            cases = small_cases()
        elif label == "many":
            cases = many_cases()
        else:
            data = args.inputs / f"{label}.json"
            cases = json.loads(data.read_text()) if data.exists() else large_cases(label)
        result = json.dumps(survey(label, cases, args.library))
        path.with_suffix(".tmp").write_text(result)
        path.with_suffix(".tmp").replace(path)
        print(result, flush=True)
