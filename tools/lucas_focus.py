"""固定列宽的 Focus 入口指令重放。输入是前筛后的整数，未模拟前筛本身。"""

from .lucas_sweep import Trace, _pass
from .lucas_watch import SignMonitor

K = 16384
MASK = (1 << K) - 1


class Tracker:
    """首列选择唯一候选，余列只累计一个乘积的进位和饱和的置位数。"""

    def __init__(self):
        self.h = None
        self.carry = 1
        self.ones = 0

    def push(self, digit):
        if self.h is None:
            # 奇数模 2^K 可逆。这是对有限选择表的模拟，逆元不作为栈指令。
            v = 1 + (-pow(digit, -1, MASK+1) & MASK)
            h = v.bit_length()-1
            self.h = h if 2 <= h <= 361 and v == 1 << h else 2
        self.carry, low = divmod(((1 << self.h)-1)*digit + self.carry, MASK+1)
        self.ones = min(2, self.ones + low.bit_count())

    def hit(self):
        return self.ones + self.carry.bit_count() == 1


def entry(n, x):
    """模拟一套固定编码，返回命中块长或空值、起点判号和两栈读写计数。"""
    if n.bit_length() < 131072 or not n & 1 or not 0 <= x < 2*n:
        raise ValueError("要求至少 131072 位的奇模数和合法冗余代表")
    count = (n.bit_length()+K+1)//K
    wide, narrow = [], []
    for j in range(count):
        p = f"{(n >> (j*K)) & MASK:0{K}b}"
        y = f"{(x >> (j*K)) & MASK:0{K}b}"
        wide.append("1" + "0"*(2*K) + p + y + "0" + y)
        narrow.append("1" + y + p + "0"*(K+1))
    left, right = list("0101"), list("10110")
    a = left + list(("".join(wide)+"0")[::-1])
    b = right.copy()
    trace, tracker = Trace(), Tracker()

    def project(word):
        p = word[2*K:3*K]
        tracker.push(int(p, 2))
        return word[-K:] + p + "0"*(K+1)

    _pass(a, b, 5*K+1, project, False, trace, output_width=3*K+1)
    if a != left or b != right + list("0"+"".join(w[1:]+"1" for w in narrow)):
        raise ArithmeticError("去程帧或栈底不符")
    if tracker.hit():
        return tracker.h, None, trace

    monitor = SignMonitor()
    monitor.start(K, count, n, 1)

    def see(word):
        monitor.push(int(word[:K], 2), int(word[K:2*K], 2))
        return word

    _pass(b, a, 3*K+1, see, True, trace)
    if b != right or a != left + list(("".join(narrow)+"0")[::-1]):
        raise ArithmeticError("回程帧或栈底不符")
    monitor.finish()
    return None, monitor.events[0], trace
