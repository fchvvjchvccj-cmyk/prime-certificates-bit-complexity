"""一对栈上的单判别式实验。每列十轨，控制状态只含固定宽度的量。"""

from pathlib import Path
import argparse
import json
import random
from regression import hit


def check(n, f, u, j, k=4):
    if not (0 < f <= n and 0 < u <= n and j in (0, 1)):
        raise ValueError("无效的入口参数")
    # 入口装载属于调用者。只为回归构造与检查帧，算法不使用位数 b 或列数 N。
    base = 1 << k
    width = 10 * k
    count = 2 * ((n.bit_length() + 4 + k - 1) // k)
    stack, back = [], []

    def put(target, row):
        for value in reversed(row):
            assert 0 <= value < base
            for r in reversed(range(k)):
                target.append((value >> r) & 1)

    def get(source):
        return [sum(source.pop() << r for r in range(k)) for _ in range(10)]

    for i in reversed(range(count)):
        put(stack, [v >> (i * k) & (base - 1) for v in (n, f, u)] + [0] * 7)
    saved = stack.copy()
    sweeps = 0

    def scan():
        nonlocal sweeps
        # 一次完整往返。空栈读取决定反向，每个方向各一次。
        while stack:
            row = get(stack)
            yield row
            put(back, row)
        while back:
            put(stack, get(back))
        sweeps += 2

    # 轨 0..2 为只读输入，3 是移位源，4 是和，5 是积，6 是乘积累加器，
    # 7 是根余数，8 是根，9 是剩余轮数的一元标记。
    def setup(src, minus=0):
        borrow = -minus
        for a in scan():
            borrow, a[3] = divmod(a[src] + borrow, base)
            a[6] = 0
            a[9] = 1
        assert borrow == 0

    def shift(step):
        carry, mark, more = 0, 0, False
        for a in scan():
            carry, a[3] = divmod(a[3] * step + carry, base)
            mark, a[9] = divmod(a[9] * step + mark, base)
            more |= bool(a[9])
        return carry, more

    def product(src):
        more = True
        while more:
            digit, more = shift(base)
            carry = 0
            for a in scan():
                carry, a[6] = divmod(base * a[6] + digit * a[src] + carry, base)
            assert carry == 0

    def extract(root):
        more = True
        scale = base ** 2 if root else base
        rem, out = (7, 8) if root else (4, 5)
        while more:
            digit, more = shift(scale)
            # 仅保存每个候选的有符号进位，不保存候选的整条差。
            carries = [digit - (i * i if root else 0) for i in range(base)]
            for a in scan():
                factor = 2 * base * a[8] if root else a[1]
                for i in range(base):
                    carries[i] = (scale * a[rem] - i * factor + carries[i]) // base
            best = max(i for i in range(base) if carries[i] >= 0)
            carry = digit - (best * best if root else 0)
            digit_out = best
            for a in scan():
                factor = 2 * base * a[8] if root else a[1]
                carry, a[rem] = divmod(scale * a[rem] - best * factor + carry, base)
                digit_out, a[out] = divmod(base * a[out] + digit_out, base)
            assert carry == digit_out == 0

    setup(2)
    product(1)
    check_carry, equal = 1, True
    for a in scan():
        check_carry, v = divmod(a[6] + check_carry, base)
        equal &= v == a[0]
    if not equal or check_carry:
        raise ValueError("商与整数不符，退出此候选")
    setup(2, 1)
    extract(False)
    add, sub, positive, parity = 1, -j, False, None
    for a in scan():
        add, a[4] = divmod(a[4] + j * a[1] + add, base)
        sub, a[5] = divmod(a[5] + sub, base)
        positive |= bool(a[5])
        if parity is None:
            parity = a[4] % 2
    assert add == 0
    possible = positive and sub == 0
    if possible:
        setup(4)
        product(4)
        carry = 0
        for a in scan():
            carry, a[3] = divmod(a[6] - 4 * a[5] + carry, base)
            a[9] = 1
        possible = carry == 0
    if possible:
        extract(True)
    first = True
    for a in scan():
        possible &= a[7] == 0 and (not first or a[8] % 2 == parity)
        first = False
        a[3:] = [0] * 7
    assert stack == saved and not back
    assert sweeps <= 20 * count + 24
    return possible, sweeps, sweeps * (2 * width * count + 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--products", type=Path)
    args = parser.parse_args()
    rng = random.Random(42)
    cases = [(2, 1), (4, 6), (5, 13), (9, 2), (1, 5)]
    for b in (4, 16, 33, 65, 105, 222):
        for _ in range(8):
            f = rng.randrange(1, 1 << b)
            x, y = rng.randrange(1, f + 1), rng.randrange(1, f + 1)
            cases.extend([(f, f * x * y + x + y), (f, rng.randrange(1, 1 << b))])
    for f, u in cases:
        for j in range(2):
            assert check(f * u + 1, f, u, j)[0] == hit(f, u, j)
    print("随机和边界回归通过", 2 * len(cases))
    if args.products:
        for sub in ("lateA/k2-b67-0f", "lateA/k2-b67-1f", "lateA/k4-b105-2f", "lateB/k8-b222-3f"):
            data = json.loads((args.products / sub / "input.json").read_text(encoding="utf8"))
            for j in range(2):
                result = check(data["n"], data["q"], data["u"], j)
                assert result[0] == hit(data["q"], data["u"], j)
                print(sub, j, result)


if __name__ == "__main__":
    main()
