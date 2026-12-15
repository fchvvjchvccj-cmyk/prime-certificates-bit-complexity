"""复核 Lucas 共享链的成本，计时只覆盖构链与重放，生成样本不计入。"""

from collections import Counter
from math import gcd, prod
from time import process_time_ns

if __package__:
    from .lucas_shared_powers import build_chain, chain_lower_bound, operation_bound
else:
    from lucas_shared_powers import build_chain, chain_lower_bound, operation_bound


def _factors(n):
    """仅供小整数试除。"""
    q = 2
    while q * q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def _prime(bits, unit, known):
    """枚举 N = 1 + unit*t。用完整分解和独立模幂检查原根条件。"""
    start = ((1 << (bits - 1)) - 1 + unit - 1) // unit
    for t in range(start, min(start + 100000, ((1 << bits) - 2) // unit + 1)):
        m = unit * t
        n = m + 1
        if any(n % p == 0 for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)):
            continue
        if pow(2, m, n) != 1:
            continue
        qs = sorted(set(known).union(_factors(t)))
        for a in range(2, 50):
            if pow(a, m, n) == 1 and all(gcd(pow(a, m // q, n) - 1, n) == 1 for q in qs):
                return n, qs, a
    raise RuntimeError("未在限定区间找到满足条件的样本")


def large_cases(bits):
    # 两种分解形状分别考察大素因子、重复小因子的开销。
    for base in (3, 5):
        factors = []
        for size in (bits // 2 - 8, bits // 2 - 13):
            unit = 2
            while unit.bit_length() < size - 18:
                unit *= base
            factors.append(_prime(size, unit, [2, base])[0])
        yield _prime(bits, 2 * factors[0] * factors[1], [2, *factors])
        unit = 2
        while unit.bit_length() < bits - 18:
            unit *= base
        yield _prime(bits, unit, [2, base])


def small_cases():
    sieve = [[] for _ in range(8193)]
    for p in range(2, len(sieve)):
        if not sieve[p]:
            for n in range(p, len(sieve), p):
                sieve[n].append(p)
            if p > 2:
                yield p, sieve[p - 1], 3


def many_cases():
    """只比较共享模幂，素数连乘再加一不保证为素数。"""
    primes = [q for q in range(2, 400) if list(_factors(q)) == [q]]
    for k in (8, 12, 16, 24, 32, 48, 64):
        yield prod(primes[:k]) + 1, primes[:k], 7


def survey(label, cases, repeats, methods=("best", "hybrid", "hybrid_safe")):
    stats = {name: Counter() for name in methods}
    for n, qs, base in cases:
        m = n - 1
        expected = (pow(base, m, n), {q: pow(base, m // q, n) for q in qs})
        lower = chain_lower_bound(m, qs)
        for name, row in stats.items():
            start = process_time_ns()
            c = build_chain(m, qs, strategy=name)
            plan = process_time_ns() - start
            start = process_time_ns()
            for _ in range(repeats):
                actual = c.mod_powers(base, n)
            replay = process_time_ns() - start
            assert actual == expected
            if isinstance(label, int):
                assert c.lucas_conditions(base)
            count, sq = len(c.parents), c.squarings
            assert lower <= count <= operation_bound(m, qs, name)
            if name == methods[0]:
                reference, old_sq = count, sq
            assert count <= reference
            if name.endswith("_safe"):
                assert sq <= old_sq and count - sq <= reference - old_sq
            row.update(n=1, total=count, squares=sq, other=count - sq, better=int(count < reference),
                       optimal=int(count == lower), plan=plan, replay=replay)
    for name, row in stats.items():
        plan = row.pop("plan") / row["n"] / 1000
        replay = row.pop("replay") / row["n"] / repeats / 1000
        print(label, name, dict(row), f"构链 {plan:.2f} μs，重放 {replay:.2f} μs", flush=True)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snow", action="store_true", help="以上一轮 hybrid 为基准比较两种多叉策略")
    args = parser.parse_args()
    names = ("hybrid", "snow", "snow_safe") if args.snow else ("best", "hybrid", "hybrid_safe")
    survey("small", small_cases(), 20, names)
    if args.snow:
        survey("many", many_cases(), 5, names)
    for size in (256, 512, 1024, 2048):
        survey(size, large_cases(size), 5, names)
