"""读回整数包，独立实现判别式、缩包及逐因子剥除。只给次数或带前提的费用。"""

from argparse import ArgumentParser
from dataclasses import asdict, dataclass, field
from json import dumps, loads
from math import gcd, isqrt, prod
from pathlib import Path

from experiment import require
from packet import Piece, certified_prime, exact_order, scale, verify, verify_piece
from reached import calls, cm


def hit(f: int, u: int, j: int) -> bool:
    p, r = divmod(u - 1, f)
    s = r + 1 + f * j
    disc = s * s - 4 * (p - j)
    if p <= j or disc < 0:
        return False
    d = isqrt(disc)
    return d * d == disc and (s - d) % 2 == 0


@dataclass
class Count:
    """记录高到低模幂的离散操作，不以 Python 秒数或大整数操作数代替实机指令。"""

    powers: list[int] = field(default_factory=list)
    squares: int = 0
    multiplies: int = 0
    adds: int = 0
    writes: int = 0
    gcds: int = 0

    def power(self, a: int, e: int, n: int) -> int:
        require(0 < e and 0 < a < n, "幂参数超出试验范围")
        before = self.squares + self.multiplies
        y = a
        for i in reversed(range(e.bit_length() - 1)):
            y = y * y % n
            self.squares += 1
            self.writes += y.bit_length()
            if (e >> i) & 1:
                y = y * a % n
                self.multiplies += 1
                self.writes += y.bit_length()
        self.powers.append(self.squares + self.multiplies - before)
        require(self.powers[-1] == calls(e) and y == pow(a, e, n), "二进制幂计数不符")
        return y

    def data(self, b: int, k: int = 32) -> dict:
        total = self.squares + self.multiplies
        columns = (b + k - 1) // k
        scan = (16 * k + 8) * columns ** 2 + 4 * columns
        return dict(**asdict(self), modular=total, scan_lower=total * scan, V=cm(b, 0), U=cm(b, 1))


def proth_count(q: int) -> dict:
    count = Count()
    require(q >= 2 ** 20 and certified_prime(q), "缺少 Proth 认证")
    for a in range(2, 64):
        if count.power(a, (q-1)//2, q) == q-1:
            return dict(base=a, **count.data(q.bit_length()))
    raise ArithmeticError("试验的 q 认证失败")


def read_piece(data: dict) -> Piece:
    return Piece(tuple(data["poly"]), tuple(data["cuts"]))


def screen(k: int, n: int, q: int, y: int, packet: tuple[Piece, ...]) -> tuple[str, bool]:
    require(n > 1 and (n-1) % q == 0 and certified_prime(q), "分解无效")
    u, z = (n-1)//q, scale(k, n)
    require(k >= 2 and 2 ** z > 4 * k and q >= 2 ** ((k+2)*z), "短包门槛无效")
    if not 1 < y < n:
        return "平凡投影", False
    if pow(y, q, n) != 1:
        return "幂失败", False
    if n < (q+1)**2:
        return "平方门槛", True
    if hit(q, u, 0):
        return "命中0", False
    if n < q**3:
        return "立方未命中", True
    if hit(q, u, 1):
        return "命中1", False
    require(k > 6 and len(packet) == k-6, "需按短包长度读入")
    for i in reversed(range(k-6)):
        if not verify_piece(k, n, q, u, i, packet[i]):
            return f"短包拒绝段{i}", False
    return f"短包通过{len(packet)}段", True


def audit(name: str, data: dict, packet: tuple[Piece, ...]) -> dict:
    n, k, q, y = (data[x] for x in ("n", "k", "q", "y"))
    u, b = (n-1)//q, n.bit_length()
    old = verify(k, n, q, y, (q,), packet)
    stage, new = screen(k, n, q, y, packet[:max(0, k-6)])
    require(old == new and new == data.get("accepted", not data.get("factors", [])), "真假不符")
    ok_power = 1 < y < n and pow(y, q, n) == 1
    require(ok_power == exact_order(n, q, y, (q,)), "本组输入的两种阶判断不一致")
    supplied = "witness" in data
    cnt = Count()
    if not supplied:
        require(cnt.power(2, u, n) == y, "给定底数不可达")
    if y > 1:
        require((cnt.power(y, q, n) == 1) == ok_power, "给定阶元有误")
    qcost = proth_count(q)
    result = dict(name=name, bits=b, given_y=supplied, qcost=qcost, accepted=new, stage=stage,
                  hits=[hit(q, u, j) for j in range(2)], **cnt.data(b))
    print(name, "给定y" if supplied else "底数2", "幂组", cnt.powers, "q认证",
          qcost["base"], qcost["modular"], "保存位数", cnt.writes, "Hit", result["hits"],
          "结局", stage, "必要扫描", result["scan_lower"], "V", result["V"])
    return result


def attempt(n: int, a: int, factors: list[int]) -> tuple[str, bool, dict]:
    """实现 Decision.attempt。输入表单列校验，此处未求解通用分解。"""
    require(prod(factors) == n - 1 and all(certified_prime(q) for q in factors), "表未获认证")
    cnt, b = Count(), n.bit_length()
    if not 0 < a < n or cnt.power(a, n-1, n) != 1:
        return "费马幂拒绝", False, cnt.data(b)
    f, acc, left = 1, 1, n-1
    for q in factors:
        left //= q
        y = cnt.power(a, f*left, n)
        if y != 1:
            f *= q
            acc = acc * (y+n-1) % n
            cnt.multiplies += 1
            cnt.adds += 2
            cnt.writes += acc.bit_length()
    require((n-1) % f == 0 and pow(a, f, n) == 1 and left == 1, "剥除不变量失败")
    if n >= f**3:
        return "阶太小", False, cnt.data(b)
    cnt.gcds += 1
    if gcd(n, acc) != 1:
        return "积gcd拒绝", False, cnt.data(b)
    if hit(f, (n-1)//f, 0):
        return "判别式拒绝", False, cnt.data(b)
    return "通过", True, cnt.data(b)


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = []
    for tag in ("final4", "accurate10"):
        for f in sorted((args.root/tag).glob("*.json")):
            data = loads(f.read_text(encoding="utf-8"))
            packet = tuple(read_piece(p) for p in data["packet"])
            result.append(audit(f.stem, data, packet))
    routes = []
    for tag in ("lateA", "lateB"):
        for f in sorted((args.root/tag).glob("*/input.json")):
            data = loads(f.read_text(encoding="utf-8"))
            packet = tuple(read_piece(loads((f.parent/f"{i}.json").read_text(encoding="utf-8"))["piece"])
                           for i in range(data["k"]-2))
            result.append(audit(f.parent.name, data, packet))
            if data["k"] == 2:
                n, q = data["n"], data["q"]
                for a in ((1, 2, 4) if not data["factors"] else (2,)):
                    name, accepted, count = attempt(n, a, [2, q])
                    require(accepted == (not data["factors"] and a != 1), "一般阶结论失败")
                    print("剥除", f.parent.name, a, name, count)
                    routes.append(dict(case=f.parent.name, a=a, stage=name, count=count))
    require(len(result) == 10 and len(routes) == 4, "输入不完整")
    name, accepted, count = attempt(561, 5, [2, 2, 2, 2, 5, 7])
    require(name == "积gcd拒绝" and not accepted and not hit(80, 7, 0), "合成阶反例失败")
    print("反例", name, count)
    args.output.write_text(dumps({"screen": result, "strip": routes}, ensure_ascii=False, indent=1)
                           + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
