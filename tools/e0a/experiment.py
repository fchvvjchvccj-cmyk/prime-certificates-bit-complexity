"""生成有独立阶见证的素数与合数，并把原始包保存在调用者指定的云端目录。"""

import argparse
from dataclasses import asdict, replace
from json import dumps, loads
from math import gcd
from pathlib import Path
from time import process_time

from packet import Piece, Stats, certified_prime, evaluate, exact_order, generate, scale, verify


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ArithmeticError(message)


def find_factor(k: int, z: int) -> int:
    exponent = (k + 2) * z
    if exponent < 25:
        raise ValueError("本组输入生成器要求阶的指数下界至少为 25")
    for j in range(4096, 8192):
        q = (j << (exponent - 12)) + 1
        if certified_prime(q):
            return q
    raise ValueError("没有生成大素因子")


def prime_input(k: int, z: int, q: int) -> tuple[int, int, int]:
    bits = 4 * k * z
    shift = max(bits // 2 + 1, bits - q.bit_length() - 11)
    lower = ((1 << (bits - 1)) - 1) // (q << shift) + 1
    for c in range(lower, lower + 20000):
        u = c << shift
        p = q * u + 1
        if p.bit_length() > bits:
            break
        if certified_prime(p):
            for a in range(2, 128):
                y = pow(a, u, p)
                if exact_order(p, q, y, (q,)):
                    return p, y, 0
    raise ValueError("没有生成满足长度的 Proth 素数")


def order_divisor(q: int, lower: int) -> tuple[int, int, int]:
    # 找到这样一个阶元时，q^2>d 与阶约束还能独立证明 d 是素数。
    for x in range(lower + lower % 2, lower + 40000, 2):
        d = q * x + 1
        if d >= q * q:
            break
        y = pow(2, x, d)
        if exact_order(d, q, y, (q,)):
            return d, y, x
    raise ValueError("没有生成具有相应阶的素因子")


def composite_input(k: int, z: int, q: int, square: bool) -> tuple[int, int, int]:
    # 选 d 和 e，利用中国剩余定理令合数上存在真 q 阶元。平方时用提升。
    lower = (3 << (2 * k * z - 2)) // q + 1
    d, yd, x = order_divisor(q, lower)
    if square:
        n = d * d
        y = pow(yd, d, n)
    else:
        e, ye, _ = order_divisor(q, x + 2)
        n = d * e
        y = yd + d * (((ye - yd) * pow(d, -1, e)) % e)
    require(n.bit_length() <= 4 * k * z and scale(k, n) == z, "合数位数不符")
    require(gcd(n, y - 1) == 1 and y > 1 and n % (q * x + 1) == 0, "阶元或真因子错误")
    return n, y, x


def run_case(k: int, z: int, mode: str, output: Path, block: int, precision: int | None) -> None:
    q = find_factor(k, z)
    if mode == "prime":
        n, y, witness = prime_input(k, z, q)
    else:
        n, y, witness = composite_input(k, z, q, mode == "square")
    require(scale(k, n) == z and (1 << z) > 4 * k, "参数无效")
    require(q >= 1 << ((k + 2) * z) and (n - 1) % q == 0, "因子门槛错误")
    require(exact_order(n, q, y, (q,)), "第一道阶检查失败")
    stats = Stats()
    key = f"k{k}-z{z}-{mode}"
    print("开始", key, "输入位数", n.bit_length(), "阶位数", q.bit_length(), flush=True)
    start = process_time()
    parts = output / (key + "-parts")
    parts.mkdir(parents=True, exist_ok=True)

    def checkpoint(i: int, piece: Piece) -> None:
        temp = parts / f"{i}.tmp"
        temp.write_text(dumps(dict(n=n, q=q, piece=asdict(piece), swaps=stats.swaps)) + "\n",
                        encoding="utf-8")
        temp.replace(parts / f"{i}.json")
        print("段", i, "交换", stats.swaps, "CPU 秒", round(process_time() - start, 3), flush=True)

    saved = []
    for i in range(k - 2):
        path = parts / f"{i}.json"
        if not path.is_file():
            break
        record = loads(path.read_text(encoding="utf-8"))
        require(record["n"] == n and record["q"] == q, "检查点输入不匹配")
        saved.append(Piece(tuple(record["piece"]["poly"]), tuple(record["piece"]["cuts"])))
    packet = generate(k, n, q, stats, block=block, precision=precision,
                      checkpoint=checkpoint, saved=tuple(saved))
    used = process_time() - start
    accepted = verify(k, n, q, y, (q,), packet)
    require(accepted == (mode == "prime"), "排除包给出的结论有误")
    if witness:
        index = (witness.bit_length() - 1) // z
        require(index < k - 2 and witness in packet[index].cuts, "没有列出真因子所对应的断点")
        require(evaluate(packet[index].poly, witness) == 0, "真因子所对应的断点不是根")
    else:
        head = packet[0]
        tampered = [
            (replace(head, poly=(0,) * len(head.poly)),) + packet[1:],
            (replace(head, poly=(head.poly[0] + 1,) + head.poly[1:]),) + packet[1:],
            (replace(head, cuts=head.cuts[:-1]),) + packet[1:],
            (replace(head, cuts=(head.cuts[0],) + head.cuts),) + packet[1:],
            packet[:-1],
        ]
        for variant in tampered:
            require(not verify(k, n, q, y, (q,), variant), "接受伪造排除包")
        require(not verify(k, n, q, 1, (q,), packet), "接受错误阶元")
        require(not verify(k, n, q, y, (), packet), "接受不完整的素因子清单")
    record = dict(k=k, z=z, n=n, q=q, y=y, witness=witness, accepted=accepted,
                  packet=[asdict(piece) for piece in packet], stats=asdict(stats))
    output.mkdir(parents=True, exist_ok=True)
    tmp = output / f"{key}.tmp"
    tmp.write_text(dumps(record) + "\n", encoding="utf-8")
    tmp.replace(output / f"{key}.json")
    print("完成", key, "接受", accepted, "分割点", [len(p.cuts) for p in packet],
          "发现真因子", bool(witness), "交换", stats.swaps, "活跃峰值", stats.max_active,
          "生成 CPU 秒", round(used, 3), flush=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--k", type=int, default=4)
    parser.add_argument("--z", type=int, default=8)
    parser.add_argument("--mode", choices=("prime", "semiprime", "square", "all"), default="all")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--block", type=int, default=2)
    parser.add_argument("--digits", type=int)
    args = parser.parse_args()
    cases = ("prime", "semiprime", "square") if args.mode == "all" else (args.mode,)
    for mode in cases:
        run_case(args.k, args.z, mode, args.out, args.block, args.digits)


if __name__ == "__main__":
    main()
