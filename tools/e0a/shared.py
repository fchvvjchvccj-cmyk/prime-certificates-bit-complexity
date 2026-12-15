"""对照逐项剥除与自适应共享幂。这里只统计离散运算数和给定扫描方案的费用。"""

from argparse import ArgumentParser
from dataclasses import dataclass, field
from itertools import groupby
from json import loads
from math import gcd, prod
from pathlib import Path

from audit_cases import attempt, hit
from experiment import require
from packet import certified_prime
from reached import calls, cm


@dataclass
class Audit:
    powers: list[int] = field(default_factory=list)
    joins: int = 0
    copies: int = 0
    terminal: int = 0

    def power(self, n, x, e):
        require(0 <= x < n and e > 0, "共享幂参数超界")
        self.powers.append(calls(e))
        return pow(x, e, n)


def solve(n, x, l, known, log):
    """与 Shared.solve 保持同一求值顺序。x 可以是合数输入上的非单位。"""
    if x == 1:
        return 1, 1
    if len(l) == 1:
        q = l[0]
        if not known:
            log.terminal += 1
            if log.power(n, x, q) != 1:
                return None
        return q, (x+n-1) % n
    log.copies += 1
    cut = len(l)//2
    left, right = l[:cut], l[cut:]
    y = log.power(n, x, prod(right))
    part = solve(n, y, left, known, log)
    if part is None:
        return None
    f, c = part
    z = log.power(n, x, f)
    require(pow(z, prod(right), n) == 1, "右侧已知标志失效")
    g, d = solve(n, z, right, True, log)
    log.joins += 1
    return f*g, c*d % n


def finish(n, out):
    if out is None:
        return "消去幂拒绝", False
    f, c = out
    if n >= f**3:
        return "阶太小", False
    if gcd(c, n) != 1:
        return "积gcd拒绝", False
    if hit(f, (n-1)//f, 0):
        return "判别式拒绝", False
    return "通过", True


def trial(m):
    factors = []
    q = 2
    while q*q <= m:
        while m % q == 0:
            factors.append(q)
            m //= q
        q += 1
    if m != 1:
        factors.append(m)
    return factors


def ladder(n, x, q, s, known, log):
    """同一素数的整段作为一片叶。从小到大爬幂，保留变成 1 前的差值。"""
    if x == 1:
        return 1, 1
    f = 1
    for i in range(1, s+1):
        c = (x+n-1) % n
        f *= q
        if i == s and known:
            return f, c
        x = log.power(n, x, q)
        if x == 1:
            return f, c
    return None


def grouped(n, x, groups, known, log):
    if x == 1:
        return 1, 1
    if len(groups) == 1:
        return ladder(n, x, *groups[0], known, log)
    cut = len(groups)//2
    left, right = groups[:cut], groups[cut:]
    log.copies += 1
    y = log.power(n, x, prod(q**s for q, s in right))
    part = grouped(n, y, left, known, log)
    if part is None:
        return None
    f, c = part
    z = log.power(n, x, f)
    g, d = grouped(n, z, right, True, log)
    log.joins += 1
    return f*g, c*d % n


def compare(n, x, l, display=False):
    b, h = n.bit_length(), len(l)
    old_stage, old_ok, old = attempt(n, x, l)
    audit, group_log = Audit(), Audit()
    result = solve(n, x, l, False, audit)
    groups = [(q, len(list(a))) for q, a in groupby(l)]
    compressed = grouped(n, x, groups, False, group_log)
    stage, ok = finish(n, result)
    require(ok == old_ok == finish(n, compressed)[1], "三法输出不同")
    require((result is None) == (pow(x, n-1, n) != 1), "消去判据不符")
    require(audit.terminal <= 1, "叶子重复算顶幂")
    if result:
        f, c = result
        require(compressed and compressed[0] == f, "整段法得到不同阶")
        require((n-1) % f == 0 and pow(x, f, n) == 1, "阶不是消去指数")
        for q in set(l):
            if f % q == 0:
                y = pow(x, f//q, n)
                require(y != 1, "返回阶不最小")
                require(gcd(n, c) != 1 or gcd(n, y-1) == 1, "互素传递失败")
    count = sum(audit.powers)
    require(count <= 2*((n-1).bit_length()-1)*(h.bit_length()+1), "共享幂超过上界")
    require(audit.joins < h and (not ok or b <= 3*count), "合并次数或下界不符")
    if display:
        k, columns = 32, (b+33)//32
        cost = (20*k+8)*columns**2 + (20*k+12)*columns + 6
        clock = count*cost+len(audit.powers)
        print("位数", b, "表长", h, "底数", x, "剥除", sum(old["powers"]),
              old["modular"]-sum(old["powers"]), old_stage, "共享", count,
              audit.joins, "保留父节点", audit.copies, "整段", sum(group_log.powers),
              group_log.joins, "结局", stage, "预排幂组", clock, "V", cm(b, 0),
              "共享分解", audit.powers if h <= 6 else "略", flush=True)
    return ok


def main():
    parser = ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--last", type=int, default=255)
    args = parser.parse_args()
    tests, positive = 0, 0
    for n in range(3, args.last+1):
        l = trial(n-1)
        for a in range(1, n):
            for seq in (l, list(reversed(l))):
                accepted = compare(n, a, seq)
                require(not accepted or certified_prime(n), "合数被接受")
                tests += 1
                positive += int(accepted)
    print("小输入遍历", tests, "接受", positive, flush=True)
    special = 0
    for file in sorted((args.root/"lateA").glob("*/input.json")):
        data = loads(file.read_text(encoding="utf-8"))
        if data["k"] != 2:
            continue
        n, q = data["n"], data["q"]
        for a in ((1, 2, 4) if not data["factors"] else (2,)):
            compare(n, a, [2,q], True)
            special += 1
    require(special == 4, "缺少既有路径")
    for n, x in [(561,5), (65537,3), (65537,4), (2311,3), (30031,2)]:
        compare(n, x, trial(n-1), True)
    for s in (64, 128, 256, 512):
        for j in range(1, 4096, 2):
            n = j * (1 << s) + 1
            if not certified_prime(n):
                continue
            x = next(a for a in range(2,64) if pow(a, (n-1)//2, n) == n-1)
            require(compare(n, x, [2]*s+trial(j), True), "二幂阶样例未通过")
            break
        else:
            raise ArithmeticError("没有找到测试素数")


if __name__ == "__main__":
    main()
