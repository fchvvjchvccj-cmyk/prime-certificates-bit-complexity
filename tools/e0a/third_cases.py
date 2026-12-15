"""逐指令模拟四段输入的双栈计数器，另以整数公式、位串和小模数表作对照。"""

from math import gcd


def bits(x, width=0):
    return format(x, f"0{width}b")[::-1]


heads = [bits(x, 32) for x in (163916809, 4278226894, 656862, 4294955542)]
# 将第二、四段的首零归入前一段，保证下一固定头的首位与间隙相反。
fixed = (heads[0] + "0", heads[1][1:], heads[2] + "0", heads[3][1:], bits(80))
fill = "0101"


def reference(t):
    x = 1 << (16 + 18 * t)
    a = 9 * x**4 + 2011 * x**2 + 12803
    b = 2 * x * (18 * x**2 + 679)
    n = a * a - 37 * b * b
    assert n.bit_length() == 135 + 144 * t and gcd(n, 12 * b) == 1
    root = -a * pow(b, -1, n) % n
    y = (x + root) % n
    assert root * root % n == 37 and (9 * y**4 + 13 * y**2 + 1) % n == 0
    for sign, h in ((1, 7), (-1, 19)):
        assert ((1 + sign * 3 * y**2)**2 + h * y**2) % n == 0
    assert [n % p for p in (3, 5, 7, 13, 19, 37)] == [2, 2, 2, 12, 17, 3]
    return bits(n)


class Tape:
    def __init__(self):
        self.a = []
        self.b = []
        self.time = 0

    def put(self, stack, bit):
        self.time += 1
        stack.append(bit)

    def get(self, stack):
        self.time += 1
        return stack.pop() if stack else None

    def increment(self, lane):
        # B 的最低四位位于栈顶。A 上的临时段以 0 封底，每列另有标记 1。
        self.put(self.a, 0)
        carry = True
        while carry:
            lo = self.get(self.b)
            col = [0] * 4 if lo is None else [lo] + [self.get(self.b) for _ in range(3)]
            carry = col[lane] == 1
            col[lane] ^= 1
            for bit in col:
                self.put(self.a, bit)
            self.put(self.a, 1)
        while self.get(self.a):
            for _ in range(4):
                self.put(self.b, self.get(self.a))

    def finish(self):
        same = True
        while True:
            bit = self.get(self.b)
            if bit is None:
                return same
            for _ in range(3):
                if self.get(self.b) != bit:
                    same = False


def simulate(word):
    tape = Tape()
    part = pos = rem = 0
    bad = False
    # 四个统计数只供断言，程序分支不读取它们。
    increments = [0] * 4
    for v in word:
        tape.time += 1
        tape.put(tape.a, int(v))
        if bad:
            continue
        if pos == len(fixed[part]):
            if part == 4:
                bad = True
                continue
            if v == fill[part]:
                rem = (rem + 1) % 36
                if rem == 0:
                    tape.increment(part)
                    increments[part] += 1
                continue
            if rem:
                bad = True
                continue
            part += 1
            pos = 0
        if fixed[part][pos] != v:
            bad = True
        pos += 1
    tape.time += 1
    same = tape.finish()
    ok = not bad and same and part == 4 and pos == len(fixed[4])
    assert not tape.b and tape.a == list(map(int, word))
    height = max(increments).bit_length()
    visits = sum(2 * k - k.bit_count() for k in increments)
    # 新增高列时仅一次空栈读取，少三次，最后清栈按每列四步。
    assert tape.time == 2 * len(word) + 2 + 2 * sum(increments) + 18 * visits + height
    assert 12 * tape.time <= 37 * len(word) + 24
    return ok, tape.time


def main():
    count = 0
    for t in (0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 910, 911):
        w = reference(t)
        assert w == "".join(h + f * (36 * t) for h, f in zip(heads, fill)) + bits(80)
        ok, cost = simulate(w)
        assert ok
        print("hit", t, len(w), cost, int(w[::-1], 2) % 11)
        if t <= 4:
            for i, bit in enumerate(w):
                mutant = w[:i] + ("1" if bit == "0" else "0") + w[i + 1:]
                assert not simulate(mutant)[0]
                count += 1
        for i in range(4):
            for extra in (1, 35, 36, 72):
                bad = "".join(h + f * (36 * t + extra * (i == j))
                              for j, (h, f) in enumerate(zip(heads, fill))) + bits(80)
                assert not simulate(bad)[0]
                count += 1
    print("miss", count)
    for b in (0, 1, 35, 36, 101, 131072):
        assert not simulate(fixed[0] + "0" * b)[0]
    print("truncated", 6)


if __name__ == "__main__":
    main()
