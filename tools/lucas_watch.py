"""在三轨平方最后一次回扫时识别正负一。供公开证书的指令计数实验使用。"""

from .lucas_sweep import replay


class SignMonitor:
    """最高三列确定每种符号的唯一候选商。其余列只更新两个余量。"""

    def __init__(self, *, separate=False, clean=False):
        self.separate = separate
        self.clean = clean

    def start(self, k, columns, n, length):
        if k < 5 or n <= 0 or n % 2 == 0 or min(columns, length) < 1:
            raise ValueError("要求块宽至少为 5、正奇模数、正列数和正段长")
        self.radix = 1 << k
        if not 4*n <= 1 << (k*columns) <= 4*self.radix*n:
            raise ValueError("模数不满足监视器的上下界")
        self.cap = 4*self.radix + 2
        self.columns = columns
        self.length = length
        self.events = []
        self._reset()

    def _reset(self):
        self.seen = self.top = self.mod = 0
        self.pending = [None, None]

    def push(self, z, p):
        """传入回扫已生成的结果块和模数块，从高到低。"""
        base = self.radix
        if not (0 <= z < base and 0 <= p < base and self.seen < self.columns):
            raise ValueError("非法数位或列数")
        self.seen += 1
        if self.seen <= 3:
            self.top = base*self.top + z
            self.mod = base*self.mod + p
            if self.seen == min(3, self.columns):
                if not self.mod or (self.seen == 3 and self.mod <= self.cap):
                    raise ArithmeticError("高位模数不足")
                # 顺序为正一、负一。短帧只在终态检查零余量。
                for neg, sign in enumerate((-1, 1)):
                    c, h = divmod(base**self.seen + sign*self.top, self.mod)
                    if c < self.cap and h <= self.cap:
                        self.pending[neg] = c, h
            return
        for neg, sign in enumerate((-1, 1)):
            if self.pending[neg] is not None:
                c, h = self.pending[neg]
                h = base*h + sign*z - c*p
                self.pending[neg] = (c, h) if 0 <= h <= self.cap else None

    def finish(self):
        if self.seen != self.columns:
            raise ArithmeticError("检查器未收到整帧")
        flags = tuple(x is not None and x[1] == 0 for x in self.pending)
        self.events.append(flags)
        self._reset()
        return any(flags)

    @property
    def unread(self):
        """列表末尾是栈顶。仅供核对提前退出后的栈底。"""
        left = self.length - len(self.events)
        return list("0" + "1"*(left-1)) if left else []


def until_sign(x, n, k, limit, *, separate=False, clean=False):
    """输入为蒙哥马利代表。只在每次平方之后检查，返回结果、判定位序列和实际计数。"""
    if k < 5:
        raise ValueError("块宽至少为 5")
    columns = (n.bit_length()+k+1)//k
    monitor = SignMonitor(separate=separate, clean=clean)
    z, trace = replay(x, n, k, columns, limit, monitor=monitor)
    return z, monitor.events, trace
