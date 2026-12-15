"""云端复核八轨、九轨及二幂入口。这里只重演算术与费用，逐指令证明见 Lean。"""

import argparse
import json
import runpy
from math import isqrt
from pathlib import Path

ref = runpy.run_path(str(Path(__file__).with_name("regression.py")))


def digits(z, width, k, mode, f=0):
    """以带符号整除给出终进位，按固定控制表选取最大可行位。"""
    base = 1 << k
    radix = base * base
    cap = 1 << width
    assert 0 <= z < cap and width % (2 * k) == 0
    a, r, mark = 0, 0, 1
    while mark:
        last, mark = divmod(mark * radix, cap)
        d, z = divmod(z * radix, cap)
        if mode == "mul":
            a = radix * a + d * f
        else:
            x = radix * r + d
            limit = radix if mode == "div" else base
            trial = [x - i * (f if mode == "div" else 2 * base * a + i) for i in range(limit)]
            chosen = max(i for i, t in enumerate(trial) if t // cap >= 0)
            a = limit * a + chosen
            r = trial[chosen]
        assert 0 <= a < cap and 0 <= r < cap and bool(last) == (mark == 0)
    assert z == 0
    return a, r


def run(n, f, k):
    assert 0 < f < n and k > 0
    b = n.bit_length()
    steps = (b + 2 * k - 1) // (2 * k)
    width = 2 * k * steps
    u, rem = digits(n - 1, width, k, "div", f)
    assert (u, rem) == divmod(n - 1, f)
    rounds = 3 * steps + 2
    result = False
    core = None
    if rem:
        rounds += 1
    else:
        p, r = digits(u - 1, width, k, "div", f)
        assert (p, r) == divmod(u - 1, f)
        s = r + 1
        sq, _ = digits(s, width, k, "mul", s)
        assert sq == s * s and sq < n
        delta = sq - 4 * p
        if p > 0 and delta >= 0:
            d, rest = digits(delta, width, k, "root")
            assert d == isqrt(delta) and delta == d * d + rest
            result = rest == 0
            if result:
                assert d % 2 == s % 2
            inner = 9 * steps + 5
        else:
            inner = 6 * steps + 4
        assert result == ref["hit"](f, u, 0)
        rounds += inner
        core = inner * (32 * width + 2)
    assert rounds <= 12 * steps + 7
    return result, core, rounds * (36 * width + 2), b + 27 * width + 1


def dyadic(n, k, m):
    assert n % 2 == 1 and n > 1
    f = (n - 1) & (1 - n)
    hit, _, cost, setup = run(n, f, k)
    sparse = n - 1 == f and (n.bit_length() - 1) % 3 == 0
    stop = ref["blocked"](n, m) or sparse
    return f, stop, hit, setup + 2 + (0 if stop else cost)


def stress():
    count = 0
    for k in (1, 2, 3):
        for n in range(3, 101):
            for f in range(1, n):
                hit, _, _, _ = run(n, f, k)
                expect = any((f * x + 1) * (f * y + 1) == n
                             for x in range(1, min(f, (isqrt(n) - 1) // f) + 1)
                             for y in range(x, f - x + 1))
                assert hit == expect
                count += 1
    print("小输入及不整除情形", count, flush=True)
    count = 0
    for m in (1, 3, 105, 1155):
        for shift in (5, 18, 71, 113):
            t = 1 << (shift + m.bit_length())
            f = t * t
            for want, x in ((True, m), (False, m * (f + 3 * t + 3))):
                n = (f * x + 1) * (f * 2 * m + 1)
                assert ref["hit"](f, (n - 1) // f, 0 if want else m)
                for k in (1, 4):
                    q, stop, hit, charge = dyadic(n, k, m)
                    assert q == f and not stop and hit == want
                    b = n.bit_length()
                    steps = (b + 2 * k - 1) // (2 * k)
                    height = 2 * k * steps
                    assert charge == b + 27 * height + 3 + (12 * steps + 7) * (36 * height + 2)
                    count += 1
    print("最长开方两种出口", count, flush=True)
    for k in (13764, 16384, 32768):
        for b in (2 * k, 2 * k + 1, 4 * k - 1, 4 * k, 4 * k + 1, 1000 * k + 1):
            steps = (b + 2 * k - 1) // (2 * k)
            height = 2 * k * steps
            cost = (12 * steps + 7) * (36 * height + 2)
            assert 12 * cost <= b * b
            assert b + 27 * height + 4 + cost < ref["budget"](b)
    print("大块宽边界", 18, flush=True)


def examples(products):
    for sub in ("lateA/k2-b67-0f", "lateA/k2-b67-1f", "lateA/k4-b105-2f", "lateB/k8-b222-3f"):
        path = products / sub / "input.json"
        check = ref["check"](path)
        data = json.loads(path.read_text(encoding="utf8"))
        n, q = data["n"], data["q"]
        found, core, cost, _ = run(n, q, 4)
        assert found == check["hit"][0]
        print(sub, found, core, cost, dyadic(n, 4, 105), check["V"], flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("复核需要启用断言")
    parser = argparse.ArgumentParser()
    parser.add_argument("--products", type=Path)
    args = parser.parse_args()
    stress()
    if args.products:
        examples(args.products)
