"""用相同分解和底数比较三种判定计划。计时单位为毫秒。"""

import argparse
import json
from math import gcd
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from .benchmark_lucas_shared import many_cases, small_cases
from .lucas_flex import _cached, flex_bound, plan_lucas
from .lucas_native import MontgomeryBatch
from .lucas_shared_powers import build_chain


def timed(f, repeats=1):
    samples = []
    for _ in range(repeats):
        start = perf_counter_ns()
        result = f()
        samples.append((perf_counter_ns() - start) / 1e6)
    return result, median(samples)


def survey(label, cases, library):
    counts = {k: [0, 0] for k in ("snow", "fast", "compact", "safe")}
    planning = dict.fromkeys(counts, 0.)
    shortened = dict.fromkeys(counts, 0)
    timings = {}
    shifted = exports = fixed = unshifted = 0
    large = isinstance(label, int)
    for num, (n, qs, a) in enumerate(cases, 1):
        m = n - 1
        old, elapsed = timed(lambda: build_chain(m, qs, strategy="snow"))
        planning["snow"] += elapsed
        s = old.squarings
        counts["snow"][0] += s - 1
        counts["snow"][1] += len(old.parents) - s
        one = old.lucas_conditions(a)
        # 只更改固定目标，关闭平移与混合代表元，用于拆分收益。
        half = build_chain(m // 2, [q for q in qs if q != 2], strategy="snow")
        fixed += min(len(half.parents), len(old.parents) - 1)
        plain = _cached(m, tuple(sorted(qs)), "compact", (1, 1), shifted=False)
        assert plain.check(a) == one and all(b == 0 for _, _, b, _ in plain.tests)
        unshifted += len(plain.parents)
        for mode in ("fast", "compact", "safe"):
            _cached.cache_clear()
            make = lambda: plan_lucas(m, qs, mode=mode)
            p, elapsed = timed(make)
            planning[mode] += elapsed
            assert p.check(a) == one and p.verify(qs)
            assert len(p.parents) <= flex_bound(m, qs, mode)
            if mode != "fast":
                assert len(p.parents) < len(old.parents)
            if mode == "safe":
                assert p.counts[0] < s and p.counts[1] <= len(old.parents) - s
            shortened[mode] += len(p.parents) < len(old.parents) - 1
            for i, cost in enumerate(p.counts):
                counts[mode][i] += cost
            if mode == "compact":
                shifted += any(b for _, _, b, _ in p.tests)
            if not large or mode == "safe":
                continue

            def measure(k, f):
                value, ms = timed(f, 5)
                timings[k] = timings.get(k, 0.) + ms
                return value

            assert measure(mode + "_cached", make) is p
            batch = [a + i for i in range(8)]
            if mode == "fast":
                expect = [pow(x, m, n) == 1 and all(
                    gcd(pow(x, m // q, n) - 1, n) == 1 for q in qs) for x in batch]
                assert expect[0]
                assert measure("snow_py_1", lambda: old.lucas_conditions(a))
            assert measure(mode + "_py_1", lambda: p.check(a))
            if not library:
                continue
            native = measure(mode + "_prepare", lambda: MontgomeryBatch(p, library))
            assert measure(mode + "_native_1", lambda: native.check([a])) == [True]
            if mode == "compact":
                exports += len(native.slots)
                assert measure("py_8", lambda: [p.check(x) for x in batch]) == expect
                for t in (1, 2, 4):
                    assert measure(f"native_8_t{t}", lambda: native.check(batch, t)) == expect
    print(json.dumps(dict(group=label, cases=num, counts=counts, shorter=shortened,
                          shifted=shifted, fixed=fixed, unshifted=unshifted, outputs=exports,
                          plan_ms={k: round(v, 4) for k, v in planning.items()},
                          time_ms={k: round(v, 5) for k, v in timings.items()})), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("基准必须启用断言")
    parser = argparse.ArgumentParser()
    parser.add_argument("--library")
    parser.add_argument("--inputs", type=Path, required=True)
    args = parser.parse_args()
    survey("small", small_cases(), None)
    survey("many", many_cases(), None)
    for bits in (256, 512, 1024, 2048):
        survey(bits, json.loads((args.inputs / f"{bits}.json").read_text()), args.library)
