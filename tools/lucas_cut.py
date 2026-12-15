"""第二十九轮。逐位短指数双栈程序、G6 实际投影链与位掩码频谱回归。"""
from cmath import exp, pi
from itertools import product

import lucas_fast as f


class Power:
    # 栈 A 的栈顶为最低行的第一轨。每行四轨依次存位长、倒数、指数和候选差。
    def __init__(self):
        self.a, self.b = [], []
        self.spent = 0
        self.peak = 0
        self.out = []

    def push(self, stack, bit):
        assert bit in (0, 1)
        stack.append(bit)
        self.spent += 1
        self.peak = max(self.peak, len(self.a)+len(self.b))

    def read(self, stack):
        self.spent += 1
        return stack.pop() if stack else None

    def sweep(self, phase, coins=None, digit=0):
        carry, borrow, down = digit, 0, int(phase in ("step", "write"))
        zero, last = True, True
        # 正扫时栈 B 接收行内正序，弹出时自然逆序。
        while (m := self.read(self.a)) is not None:
            d, r, t = (self.read(self.a) for _ in range(3))
            if phase == "count":
                carry, m = divmod(m+carry, 2)
                d = m
            elif phase == "seed":
                self.spent += 1
                r = next(coins)
            elif phase == "step":
                carry, r = divmod(2*r+carry, 2)
            if phase in ("seed", "step"):
                v = r-m-borrow
                t, borrow = v % 2, int(v < 0)
            if phase in ("step", "write"):
                v = d-down
                d, down = v % 2, int(v < 0)
                last &= d == 0
            if phase == "write":
                zero &= r == 0
                v = r-carry
                r, carry = v % 2, int(v < 0)
            for bit in (m, d, r, t):
                self.push(self.b, bit)
        if phase == "count" and carry:
            for bit in (1, 1, 0, 0):
                self.push(self.b, bit)
        if phase == "write":
            self.spent += 1
            self.out.append(int(zero))
        select = phase == "step" and (carry or not borrow)
        while (t := self.read(self.b)) is not None:
            r, d, m = (self.read(self.b) for _ in range(3))
            if select:
                r = t
            if phase == "step" and last:
                d = m
            for bit in (t, r, d, m):
                self.push(self.a, bit)
        return last, borrow

    def run(self, n, j, stream=None):
        # 模型的外部读入器，终止符单独计一步。无任意精度寄存器进入控制。
        enough = 0
        while n:
            enough = min(2, enough+1)
            self.spent += 1
            if not n & 1:
                self.spent += 1
                return False
            self.sweep("count", digit=1)
            n >>= 1
        self.spent += 1
        if enough < 2:
            self.spent += 1
            return False

        def bits():
            nonlocal j
            while True:
                yield j & 1
                j >>= 1
        if not self.sweep("seed", bits())[1]:
            self.spent += 1
            return False
        while True:
            digit = 0
            if stream is not None:
                self.spent += 1
                digit = next(stream)
            if self.sweep("step", digit=digit)[0]:
                break
        while not self.sweep("write", digit=1)[0]:
            pass
        self.spent += 1
        return True


def price(b, good=True, mixed=False):
    h = b.bit_length()
    count = sum(16*i.bit_length()+2 for i in range(b))+12*h
    first = b+1+count+16*h+2+h+1
    return first + (b*(2*(16*h+2)+1+int(mixed)) if good else 0)


def verify(b, j, mixed=False):
    n = (1 << b)-1
    m = Power()
    digits = [int(i % 5 in (2, 4)) for i in range(b)] if mixed else []
    ok = m.run(n, j, iter(digits) if mixed else None)
    assert ok == (j < b) and m.peak == 4*b.bit_length() and m.spent == price(b, ok, mixed)
    if ok:
        e = j << b
        if mixed:
            e += int("".join(map(str, digits)), 2)
        assert m.out == [int(i == e % b) for i in range(b)]
        if b <= 256:
            assert (1 << (e % b)) == pow(2, e, n)
    return m.spent


def g6(z=28):
    # 与原图逐层比对。重数采用三个共轭根各自的规范编号。
    group = f.P[2:]
    ds = f.digits(*f.division(group))
    m = f.Fast(6, group)
    seed = (m.op("read", data=z), 1, 0)
    u = seed
    assert ds[0] == 0
    mult = [1, 0, 0]
    early = 0
    for i, j in enumerate(ds[1:], 1):
        u = m.mul(u, u)
        mult = [2*x for x in mult]
        if j >= 0:
            u = m.sparse(u, seed, j)
            mult[j] += 1
        d = sum(mult)
        reduced = d-3*min(mult)
        assert (1 << i) <= d < (2 << i)
        assert (1 << (i-1)) <= reduced <= d
        if d <= 1 << (f.H//8):
            early += 1
    other = f.Fast(6, group)
    y = other.beta((other.op("read", data=z), 1, 0))
    assert other.ops == m.ops and other.raw(y) == m.raw(u)
    assert m.replay(88) == m.ledger(True, 88)["trips"]
    return len(ds)-1, early, d, reduced, m.ledger(True, 88)["peak"]


def spectrum():
    # 穷举小位长所有三态掩码。自由连续段的和是几何级数。
    for b, p in ((3, 5), (4, 13), (5, 29), (6, 61)):
        N = 1 << b
        for mod in (N, p):
            roots = [exp(2j*pi*i/mod) for i in range(mod)]
            for mask in product((-1, 0, 1), repeat=b):
                points = [x for x in range(mod) if all(d == -1 or d == (x >> i & 1)
                          for i, d in enumerate(mask))]
                l1 = sum(abs(sum(roots[x*a % mod] for x in points)) for a in range(mod))/mod
                bound, g = 1, 0
                for d in mask+(0,):
                    if d == -1:
                        g += 1
                    elif g:
                        bound *= g+2
                        g = 0
                assert l1 <= bound*(1 if mod == N else b+3)+1e-8


if __name__ == "__main__":
    good, partial = f.find_seeds(6, f.P[2:])
    assert good[0] == 2 and partial[0] == 28 and partial[2] == (43,)
    report = g6()
    assert report == g6(good[1]) == g6(partial[1])
    print("G6", report, good[0], partial[0], partial[2])
    for invalid in (0, 1, 2, 5, 13, 17, 1537):
        assert not Power().run(invalid, 0)
    for b in range(2, 65):
        for j in range(1 << b.bit_length()):
            for mode in (False, True):
                verify(b, j, mode)
    for b in (125, 212, 1537, 16384):
        print(b, verify(b, b-1), verify(b, b-1, True), price(b, False))
    spectrum()
    print("通过")
