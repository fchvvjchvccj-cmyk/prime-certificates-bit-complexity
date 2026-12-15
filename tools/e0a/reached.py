"""固定底数 2 的可达路径。只统计精确整数后端工作及指定实现的必要费用。"""

from argparse import ArgumentParser
from dataclasses import asdict
from json import dumps, loads
from math import gcd
from pathlib import Path
from time import process_time

from experiment import require
from packet import Piece, Stats, certified_prime, evaluate, generate, scale, verify, verify_piece


def proth_candidates(exponent: int, multipliers: tuple[int, ...]):
    """构造试验数据，不能充当按输入取得 q 的算法。"""
    shift = exponent - min(22, (exponent - 2) // 2)
    for high in range(1 << (exponent - shift), 2 << (exponent - shift)):
        q = (high << shift) + 1
        if any(q % r == 0 or any((q * c + 1) % r == 0 for c in multipliers)
               for r in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)):
            continue
        if not certified_prime(q):
            continue
        # 若 c*q+1 通过，2^c 是模它的非平凡 q 次单位根。q^2>c*q+1 保证素性。
        if all(q * q > c * q + 1 and 1 < (1 << c) < c * q + 1
               and pow(2, c * q, c * q + 1) == 1 for c in multipliers):
            yield q
    raise ArithmeticError("试验候选区间结束")


def calls(e: int) -> int:
    """从首个 1 初始化的从高到低二进制幂，不含任何模约化费用。"""
    return e.bit_length() + e.bit_count() - 2


def cm(b: int, bonus: int) -> int:
    if b <= 64:
        return 0
    half = b // 2 + 2
    return b * (half - 1 + bonus) + cm(half, bonus)


def case(k: int, n: int, q: int, factors: tuple[int, ...], path: Path, digits: int) -> None:
    key = f"k{k}-b{n.bit_length()}-{len(factors)}f"
    parts = path / key
    parts.mkdir(parents=True, exist_ok=True)
    b, z = n.bit_length(), scale(k, n)
    require((n - 1) % q == 0 and q >= 1 << (z * (k + 2)), "阶因子不满足门槛")
    require(n % 2 == 1 and certified_prime(q), "奇性或阶认证失败")
    u = (n - 1) // q
    y = pow(2, u, n)
    power = pow(y, q, n)
    g = gcd(n, y - 1)
    require(y > 1, "提前在平凡投影处停止")
    count = calls(u) + calls(q)
    blocks = (b + 31) // 32
    core = (16 * 32 + 8) * blocks ** 2 + 4 * blocks + 1
    print("路径", key, "阶位数", q.bit_length(), "幂通过", power == 1, "互素", g == 1,
          "二进制模乘数", count, "逐次装入单宽核的成本下界", count * (core - 1),
          "V", cm(b, 0), flush=True)
    if k == 2:
        require(q * q > n, "无包条件失败")
        expected = not factors
        require(verify(k, n, q, y, (q,), ()) == expected and (power == 1) == expected, "二段判定错误")
        if factors:
            require(any(1 < d < n and n % d == 0 for d in factors), "缺少合数的确定因子")
        else:
            require(g == 1, "素数见证失败")
    else:
        require(power == 1 and g == 1, "未走到余类排除包")
        require(all(1 < d < n and n % d == 0 for d in factors), "真因子检查失败")
    details = dict(k=k, n=n, q=q, u=u, y=y, gcd=g, power=power, factors=factors,
                   calls=count, core=core, U=cm(b, 1), V=cm(b, 0))
    (parts / "input.json").write_text(dumps(details) + "\n", encoding="utf-8")
    if k == 2:
        return
    stats = Stats()
    start = process_time()

    def save(index: int, piece: Piece) -> None:
        tmp = parts / f"{index}.tmp"
        tmp.write_text(dumps(dict(n=n, q=q, piece=asdict(piece))) + "\n", encoding="utf-8")
        tmp.replace(parts / f"{index}.json")
        print("完成段", index, "累计交换", stats.swaps, "CPU 秒", round(process_time() - start, 3), flush=True)

    saved = []
    for i in range(k - 2):
        if not (parts / f"{i}.json").is_file():
            break
        data = loads((parts / f"{i}.json").read_text(encoding="utf-8"))
        require((n, q) == (data["n"], data["q"]), "输入与检查点不符")
        saved.append(Piece(tuple(data["piece"]["poly"]), tuple(data["piece"]["cuts"])))
    packet = generate(k, n, q, stats, block=2, precision=digits, checkpoint=save, saved=tuple(saved))
    failures = [i for i in reversed(range(k - 2)) if not verify_piece(k, n, q, u, i, packet[i])]
    require(failures == [0], "倒序检查没有在最末一段拒绝")
    roots = [(d - 1) // q for d in factors]
    require(all(x in packet[0].cuts and evaluate(packet[0].poly, x) == 0 for x in roots),
            "遗漏实际除数")
    require(not verify(k, n, q, y, (q,), packet), "合数未拒绝")
    print("倒序最末段拒绝", key, "次数", 4 * k - 1, "根", roots,
          "断点", [len(t.cuts) for t in packet], "活跃峰值", stats.max_active, flush=True)


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--kind", choices=("short", "triple"), default="short")
    parser.add_argument("--digits", type=int, default=360)
    args = parser.parse_args()
    if args.kind == "short":
        q = next(proth_candidates(65, (2,)))
        case(2, 2 * q + 1, q, (), args.out, args.digits)
        q = next(q for q in proth_candidates(65, ()) if q % 3 == 1)
        case(2, 2 * q + 1, q, (3,), args.out, args.digits)
        q = next(proth_candidates(48, (12, 24)))
        d, e = 12 * q + 1, 24 * q + 1
        require(pow(2, 12 * q, e) == 1, "二次剩余关系失败")
        case(4, d * e, q, (d, e), args.out, args.digits)
    else:
        q = next(proth_candidates(70, (6, 12, 18)))
        d, e, f = 6 * q + 1, 12 * q + 1, 18 * q + 1
        case(8, d * e * f, q, (d, e, f), args.out, args.digits)


if __name__ == "__main__":
    main()
