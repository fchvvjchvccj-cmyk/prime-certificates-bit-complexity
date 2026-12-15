"""在云盘只读复核 E0a 输入。Python 计数只对应明确指定的算术算法。"""

import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path


def budget(b):
    if b <= 64:
        return 0
    q = b // 2 + 2
    return b * (q - 1) + budget(q)


def hit(f, u, j):
    p, r = divmod(u - 1, f)
    s = r + 1 + j * f
    p -= j
    delta = s * s - 4 * p
    if p <= 0 or delta < 0:
        return False
    d = isqrt(delta)
    if d * d != delta or (d - s) % 2:
        return False
    x, y = (s - d) // 2, (s + d) // 2
    assert 1 <= x <= y and (f * x + 1) * (f * y + 1) == f * u + 1
    return True


def blocked(n, m):
    return n == 1 or (m.bit_length() < n.bit_length() and gcd(n, m) > 1)


def small():
    assert [budget(b) for b in (65, 128, 2048)] == [2145, 10564, 2804028]
    counts = dict(prime=0, composite=0, blocked=0, one=0, two=0, residual=0)
    for f in range(2, 101):
        for u in range(1, 1001):
            n = f * u + 1
            if n % 2 == 0:
                continue
            ds = [d for d in range(2, isqrt(n) + 1) if n % d == 0]
            xs = [(d - 1) // f for d in ds if (d - 1) % f == 0]
            j0, j1 = hit(f, u, 0), hit(f, u, 1)
            assert not (j0 or j1) or xs
            if n < f ** 3:
                assert bool(xs) == j0
            # 最小的合法截断点，严格不等号不能改为向上取整。
            if xs and not j0 and not j1:
                assert min(xs) < n // f ** 3 + 1
            if not ds:
                assert not blocked(n, 105) and not j0 and not j1
            counts["composite" if ds else "prime"] += 1
            counts["blocked"] += blocked(n, 105)
            counts["one"] += j0
            counts["two"] += j1
            counts["residual"] += bool(xs) and not (j0 or j1)
    assert blocked(1, 105)
    for a in (24, 48, 96, 192, 384, 768):
        n = 2 ** (3 * a) + 1
        assert not blocked(n, 105) and n % (2 ** a + 1) == 0
        z = 2
        for _ in range(3 * a):
            z = z * z % n
            assert z not in (1, n - 1)
    return counts


def proth(q):
    t = (q - 1) & (1 - q)
    return q > 2 and q % 2 and t * t > q and any(
        pow(a, (q - 1) // 2, q) == q - 1 for a in range(2, 64)
    )


def check(path):
    data = json.loads(path.read_text(encoding="utf8"))
    n, q, k = (data[key] for key in ("n", "q", "k"))
    b, u = n.bit_length(), (n - 1) // q
    z = (b + 4 * k - 1) // (4 * k)
    assert n % 2 and proth(q) and n == q * u + 1 and u == data["u"]
    assert 4 * k < 2 ** z and q >= 2 ** (z * (k + 2)) and n < 2 ** (4 * k * z)
    y = pow(2, u, n)
    assert 1 < y == data["y"] and gcd(n, y - 1) == data["gcd"]
    order = pow(y, q, n)
    assert order == data["power"] and data["V"] == budget(b)
    fs = data["factors"]
    assert all(1 < d < n and n % d == 0 for d in fs)
    if len(fs) > 1:
        assert prod(fs) == n and order == 1 and gcd(n, y - 1) == 1
        for d in fs:
            c = (d - 1) // q
            # q 素，q²>d，验证 d 的素性所需的非平凡 q 次单位根。
            assert c * q + 1 == d and q * q > d
            assert 1 < pow(2, c, d) and pow(2, d - 1, d) == 1
    else:
        assert q ** 2 > n and (order == 1) == (not fs)
    j0, j1 = hit(q, u, 0), hit(q, u, 1)
    assert (b, len(fs), n < q ** 3, j0, j1) in {
        (67, 0, True, False, False), (67, 1, True, False, False),
        (105, 2, True, True, False), (222, 3, False, False, False)}
    calls = [w.bit_length() + w.bit_count() - 2 for w in (u, q)]
    carries = sorted(((d - 1) // q + (n // d - 1) // q - 1) // q for d in fs if d % q == 1)
    assert all(hit(q, u, j) for j in carries)
    assert sum(calls) == data["calls"]
    if k > 6:
        assert min((d - 1) // q for d in fs) < 2 ** (z * (k - 6))
    return dict(bits=b, factors=len(fs), cubic=n < q ** 3, blocked=blocked(n, 105),
                hit=[j0, j1], carries=carries, order=order == 1, binary_calls=calls,
                writes=b * sum(calls), V=budget(b))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--products", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("复核需要启用断言")
    args.out.mkdir(parents=True, exist_ok=True)
    jobs = {"small": small}
    if args.products:
        for sub in ("lateA/k2-b67-0f", "lateA/k2-b67-1f", "lateA/k4-b105-2f", "lateB/k8-b222-3f"):
            jobs[sub.split("/")[-1]] = lambda s=sub: check(args.products / s / "input.json")
    for name, job in jobs.items():
        dest = args.out / (name + ".json")
        result = job()
        if dest.exists():
            assert result == json.loads(dest.read_text(encoding="utf8"))
        else:
            tmp = dest.with_suffix(".tmp")
            tmp.write_text(json.dumps(result, sort_keys=True) + "\n", encoding="utf8")
            tmp.replace(dest)
        print(name, result, flush=True)


if __name__ == "__main__":
    main()
