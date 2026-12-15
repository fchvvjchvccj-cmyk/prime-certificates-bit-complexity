"""六进制双栈逐位重放。行内计算是定长有限控制，所有栈与外带访问单独收费。"""
from collections import Counter

LANES = (1, 2, 3, 4, 6)


def bits(x, width=None):
    return [(x >> i) & 1 for i in range(x.bit_length() if width is None else width)]


class Stop(Exception):
    """模拟首次停机，不允许拒绝后再读下一位。"""


class Machine:
    # 十个点槽，各两列。第 20 至 27 列为两份双坐标宽积，随后是乘法通道。
    def __init__(self, lanes, blend):
        assert lanes in LANES
        self.lanes, self.blend = lanes, blend
        self.cols = 28 + 5 * lanes
        self.width = 3 * self.cols + 2
        self.a, self.b, self.out = [], [], []
        self.top = [0] * self.cols
        self.push = self.pop = self.read = self.write = 0
        self.peak = self.halt = self.rounds = self.batches = 0
        self.cost = Counter()
        self.phase = "入口"
        self.maxcarry = 0

    def put(self, stack, bit):
        assert bit in (0, 1)
        stack.append(bit)
        self.push += 1
        self.peak = max(self.peak, len(self.a) + len(self.b))

    def take(self, stack):
        self.pop += 1
        return stack.pop()

    def get(self, tape):
        self.read += 1
        return next(tape, None)

    def finish(self, ok):
        self.halt += 1
        raise Stop(ok)

    def pack(self, dst, row):
        # 两个标志是乘法游标和阶段计数。其余数位的三个二进制位全部实际入栈。
        for bit in row[-2:]:
            self.put(dst, bit)
        for d in reversed(row[:-2]):
            assert 0 <= d < 6
            self.put(dst, d >> 2)
            self.put(dst, (d >> 1) & 1)
            self.put(dst, d & 1)
        self.put(dst, 1)

    def unpack(self, src):
        v = [self.take(src) + 2*self.take(src) + 4*self.take(src) for _ in range(self.cols)]
        flag = self.take(src)
        return v + [self.take(src), flag]

    def sweep(self, forward, reverse=None, end=None, drain=False):
        # a 允许有尚未读取的冷启动后缀。只在成对的零分隔符之间扫描。
        self.rounds += 1
        self.cost[self.phase] += 1
        self.put(self.a, 0)
        first = True
        while self.take(self.b):
            row = self.unpack(self.b)
            if forward(row, first) is not False:
                self.pack(self.a, row)
            first = False
        if end:
            end()
        if not drain:
            self.put(self.b, 0)
        first = True
        while self.take(self.a):
            row = self.unpack(self.a)
            if reverse:
                reverse(row, first)
            if not drain:
                self.pack(self.b, row)
            first = False
        self.maxcarry = max(self.maxcarry, max(map(abs, self.top)))

    def mount(self, tape):
        self.put(self.a, 0)
        while (d := self.get(tape)) is not None:
            self.put(self.a, d)
            self.put(self.a, 1)
        self.put(self.b, 0)
        while self.take(self.a):
            c = self.take(self.a)

            def update(row, first):
                nonlocal c
                c, row[0] = divmod(2*row[0]+c, 6)

            def extend():
                if c:
                    self.pack(self.a, [c] + [0]*(self.cols+1))
            self.sweep(update, end=extend)

        # 数位模式 5^m 0^m 1，模十二计 m，另用消标法验两段等长。
        state = size = 0

        def shape(row, first):
            nonlocal state, size
            if state == 0 and row[0] == 5:
                size = (size+1) % 12
            elif state <= 1 and row[0] == 0:
                state = 1
            elif state == 1 and row[0] == 1:
                state = 2
            else:
                self.finish(False)
        self.sweep(shape)
        if state != 2 or size not in (4, 8, 10):
            self.finish(False)
        while True:
            seen = [False, False]

            def match(row, first):
                t = int(row[0] == 0)
                if row[0] != 1 and not row[-1] and not seen[t]:
                    seen[t] = True
                    row[-1] = 1
            self.sweep(match)
            if seen[0] != seen[1]:
                self.finish(False)
            if not seen[0]:
                break

        def shrink(row, first):
            if row[0] != 5:
                return False
            row[0] = row[-1] = 0
        self.sweep(shrink)
        return size

    def copy(self, pairs):
        def move(row, first):
            old = row[:]
            for dst, src in pairs:
                row[dst:dst+2] = old[src:src+2]
        self.sweep(move)
        move(self.top, False)

    def canonical(self, u, half=False):
        # 选最大的 t 使 X-tn 非负。先并行算出低列和高列的商，再写回。
        opts = {t: [t, -t] for t in range(-6, 7)}
        def test(row, first):
            for c in opts.values():
                for j in range(2):
                    c[j] = (row[u+j]+c[j])//6
        self.sweep(test)
        # 第二列必须从首行加入第一列的最终商，不能在顶字直接相加。
        y = {t: -t+self.top[u]+c[0] for t, c in opts.items()}
        def compare(row, first):
            for t in y:
                y[t] = (row[u+1]+y[t])//6
        self.sweep(compare)
        t = max(t for t in y if self.top[u+1]+y[t] >= t)
        c = [t, -t+self.top[u]+opts[t][0]]
        parity = [0, 0]
        def write(row, first):
            for j in range(2):
                c[j], row[u+j] = divmod(row[u+j]+c[j], 6)
                if first:
                    parity[j] = row[u+j] % 2
        self.sweep(write)
        self.top[u:u+2] = [0, self.top[u+1]+c[1]-t]
        assert self.top[u+1] in (0, 1)
        if half:
            if parity[0]:
                # n=Z²+Z-1，低列为奇数，减一不借位。
                carry = 1
                def plus(row, first):
                    nonlocal carry
                    row[u] -= int(first)
                    carry, row[u+1] = divmod(row[u+1]+carry, 6)
                    if first:
                        parity[1] = row[u+1] % 2
                self.sweep(plus)
                self.top[u+1] += 1+carry
            self.divide(u, 2, parity[1])
            assert self.rem == 0

    def divide(self, u, k, low_y, v=None, low_v=0):
        # 除二可从第一行得到高列的余数。两个点可共用回扫。
        entries = [(u, low_y)] if v is None else [(u, low_y), (v, low_v)]
        carry = {}
        for pos, low in entries:
            self.top[pos+1], high = divmod(self.top[pos+1], k)
            carry[pos] = [low, high]
        nonzero = False
        def backward(row, first):
            nonlocal nonzero
            for pos, _ in entries:
                for j in range(2):
                    row[pos+j], carry[pos][j] = divmod(carry[pos][j]*6+row[pos+j], k)
                if pos == 18:
                    nonzero |= bool(row[pos] or row[pos+1] or self.top[pos+1])
        self.sweep(lambda *_: None, backward)
        for pos, low in entries:
            assert carry[pos][1] == low
        self.rem = carry[u][0]
        return nonzero

    def seed(self, size):
        # 半迹为 -1/26。n 模 26 只依赖 j 模 6，先短乘再做两次回扫短除。
        # n 模 26 分别为 11、19，其逆元分别为 19、11。
        q = 11 if size == 10 else 19
        c = [-q-1, q-1]
        def build(row, first):
            for j in range(2):
                c[j], row[j] = divmod(c[j], 6)
        self.sweep(build)
        assert c[0] == -1
        self.top[1], high = divmod(q+c[1], 26)
        def highdiv(row, first):
            nonlocal high
            row[1], high = divmod(high*6+row[1], 26)
        self.sweep(lambda *_: None, highdiv)
        def lowdiv(row, first):
            nonlocal high
            row[0], high = divmod(high*6+row[0], 26)
        self.sweep(lambda *_: None, lowdiv)
        assert high == 0

    def field(self, u, tape=None):
        # 18 为 n 的逐次短除倒计时，16 为输入位的位权。二者都实际驻栈。
        def init(row, first):
            row[18:20] = [5, 0]
            row[16:18] = [int(first), 0]
            if tape is not None:
                row[u:u+2] = [0, 0]
        self.sweep(init)
        self.top[16:20] = [0, 0, 0, 1]
        if tape is not None:
            self.top[u:u+2] = [0, 0]
        more = True
        while more:
            if tape is not None:
                bit = self.get(tape)
                if bit is None:
                    self.finish(False)
                # 未跨列整理的两低列进位直接保留，逐位移入高列时再消费。
                c = [0, self.top[u]+bit*self.top[16], 0, 2*self.top[16]]
                def add(row, first):
                    for j in range(2):
                        c[j], row[u+j] = divmod(row[u+j]+bit*row[16+j]+c[j], 6)
                        c[2+j], row[16+j] = divmod(2*row[16+j]+c[2+j], 6)
                self.sweep(add)
                self.top[u] = c[0]
                self.top[u+1] += bit*self.top[17]+c[1]
                self.top[16] = c[2]
                self.top[17] = 2*self.top[17]+c[3]
            par = []
            def look(row, first):
                if first:
                    par.extend((row[19]%2, row[u+1]%2))
            self.sweep(look)
            if tape is None:
                more = self.divide(u, 2, par[1], 18, par[0])
                self.out.append(self.rem)
                self.write += 1
            else:
                more = self.divide(18, 2, par[0])
        if tape is not None:
            # 独立检查 X<n。低列全五且高列为零、顶字一时恰为 n。
            c, all5, yz = self.top[u], True, True
            def compare(row, first):
                nonlocal c, all5, yz
                c, row[u+1] = divmod(row[u+1]+c, 6)
                all5 &= row[u] == 5
                yz &= row[u+1] == 0
            self.sweep(compare)
            self.top[u], self.top[u+1] = 0, self.top[u+1]+c
            h = self.top[u+1]
            if h > 1 or (h == 1 and (not yz or all5)):
                self.finish(False)
            self.phase = "半迹"
            self.canonical(u, half=True)
            self.phase = "输入"

    def batch(self, work, initial):
        self.batches += 1
        # work 中每项是两线性式、两个累加目标和权。线性式末项为常数。
        c = [[a[-1], b[-1]] for a, b, *_ in work]
        def setup(row, first):
            row[-2] = int(first)
            for i, (a, b, *_rest) in enumerate(work):
                pos = 28+5*i
                row[pos:pos+5] = [0]*5
                for j, f in enumerate((a, b)):
                    val = sum(k*row[u] for k, u in f[:-1])+c[i][j]
                    c[i][j], row[pos+2*j] = divmod(val, 6)
            if initial:
                row[20:28] = [0]*8
        self.sweep(setup)
        if initial:
            self.top[20:28] = [0]*8
        states = []
        for i, (a, b, *_rest) in enumerate(work):
            x, y = [sum(k*self.top[u] for k, u in f[:-1])+c[i][j]
                    for j, f in enumerate((a, b))]
            # 符号扩展、乘数顶字、积顶字、推迟到下一扫的移位数和进位。
            states.append([0, y, 0, x, 0])
        self.phase = "数位乘加"
        last = False
        while True:
            mark = 0
            val = [[0, 0, 0, 0] for _ in work]
            def step(row, first):
                nonlocal mark
                mark, row[-2] = row[-2], mark
                for i, s in enumerate(states):
                    pos = 28+5*i
                    x, y = row[pos:pos+2]
                    a = val[i]
                    if first:
                        assert y == 0
                        y = s[3]
                        a[0] = s[1] if last else row[pos+2]
                    a[1], row[pos+3] = divmod(row[pos+3]+a[0]*x+a[1], 6)
                    s[4], row[pos+4] = divmod(row[pos+4]+a[0]*y+s[4], 6)
                    a[2], row[pos] = x, a[2]
                    a[3], row[pos+1] = divmod(6*y+a[3], 6)
            prior = [0]*len(work)
            def shift(row, first):
                for i in range(len(work)):
                    q = 30+5*i
                    prior[i], row[q] = row[q], prior[i]
            self.sweep(step, shift)
            for s, (d, lo, x, hi) in zip(states, val):
                s[2] += s[4]+d*s[0]
                s[0] = 6*s[0]+hi
                s[3], s[4] = x, lo
                assert not last or lo == 0
            if last:
                break
            last = bool(mark)
        self.phase = "批间合并"
        for shift in (0, 1):
            c = [0]*4 if not shift else c
            def accumulate(row, first):
                for j in range(4):
                    pos = 20+2*j+shift
                    v = row[pos]+c[j]
                    for i, (_, _, w) in enumerate(work):
                        v += w[j]*row[31+5*i+shift]
                    c[j], row[pos] = divmod(v, 6)
            self.sweep(accumulate)
        for j in range(4):
            self.top[20+2*j] += c[j]+sum(
                w[j]*s[2] for s, (_, _, w) in zip(states, work))

    def gate(self, jobs):
        # 一个任务依次给出目的槽、左操作数、右操作数（空表示平方）、倍率、常数。
        def coord(f, a, b):
            return [(k*h, u+j) for k, u in f[:-1] for j, h in enumerate((a, b)) if h]+[a*f[-1]]
        work = []
        for i, (_, a, b, k, _) in enumerate(jobs):
            def part(x, y, u, v):
                w = [0]*4
                w[2*i:2*i+2] = [k*u, k*v]
                work.append((x, y, w))
            if b is None:
                part(coord(a, 0, 1), coord(a, 2, -1), -1, 1)
                part(coord(a, 1, 0), coord(a, 1, 2), 1, 0)
            else:
                part(coord(a, 1, 0), coord(b, 1, 0), 1, -1)
                part(coord(a, 0, 1), coord(b, 0, 1), 1, -2)
                part(coord(a, 1, 1), coord(b, 1, 1), 0, 1)
        for i in range(0, len(work), self.lanes):
            self.phase = "短乘装载"
            self.batch(work[i:i+self.lanes], i == 0)
        self.phase = "负数折叠"
        c = [[j[-1], 0] for j in jobs]
        for stage in range(4):
            def fold(row, first):
                for i, (dst, *_rest) in enumerate(jobs):
                    q = 20+4*i
                    if stage == 0:
                        x, u, y, v = row[q:q+4]
                    else:
                        x, y = row[dst:dst+2]
                        u = v = 0
                    c[i][0], row[dst] = divmod(x+v+c[i][0], 6)
                    c[i][1], row[dst+1] = divmod(y+u-v+c[i][1], 6)
            self.sweep(fold)
            for i, (dst, *_rest) in enumerate(jobs):
                x, y = c[i]
                if stage == 0:
                    u, v = self.top[20+4*i], self.top[22+4*i]
                    x, y = x+v, y+u-v
                self.top[dst:dst+2] = [x, y]
                c[i] = [y, x-y]

    def power(self, slots, double):
        def op(n, terms, right=None, k=1, const=0):
            def lin(i, f):
                return [(a, slots[i] if t == 0 else 4+4*(t-1)+2*i) for a, t in f[:-1]]+[f[-1]]
            self.gate([(s if n == 0 else 4+4*(n-1)+2*i, lin(i, terms),
                        None if right is None else lin(i, right), k, const)
                       for i, s in enumerate(slots)])
        t, r, s = [(1, 0), 0], [(1, 1), 0], [(1, 2), 0]
        if double and self.blend:
            op(1, t)
            op(2, r)
            # 第三次平方直接写到空槽，下一次装载取回 t、r、s 和混频平方。
            op(3, [(16, 2), (-18, 1), 0])
            op(0, t, [(1, 3), (108, 2), (-120, 1), 9])
            op(0, t, k=2, const=-1)
            op(0, t, k=2, const=-1)
        else:
            for _ in range(2 if double else 1):
                op(1, t)
                op(0, t, [(4, 1), -3])
                op(0, t, k=2, const=-1)

    def segment(self, slots, adjust):
        # 每隔一行放一枚计数标志，每次消去至多两枚。附加一步单独执行。
        parity = 0
        def init(row, first):
            nonlocal parity
            row[-1] = int(parity == 0 and not (adjust < 0 and first))
            parity ^= 1
        self.phase = "阶段标记"
        self.sweep(init)
        while True:
            count = 0
            def next_block(row, first):
                nonlocal count
                if row[-1] and count < 2:
                    row[-1] = 0
                    count += 1
            self.phase = "阶段标记"
            self.sweep(next_block)
            if not count:
                break
            self.power(slots, count == 2)
        if adjust > 0:
            self.power(slots, False)

    def zero(self, terms, const):
        # X=tn 等价于 x+t=sZ 和 y+s=t(Z+1)。所有终检输入的系数绝对值和至多四。
        self.phase = "零测"
        pairs = {(t, s): [const+t, s-t] for t in range(-12, 13) for s in range(-16, 17)}
        def step(row, first):
            x, y = [sum(k*row[u+j] for k, u in terms) for j in (0, 1)]
            for key, (a, b) in list(pairs.items()):
                i, r = divmod(x+a, 6)
                j, z = divmod(y+b, 6)
                if r or z:
                    del pairs[key]
                else:
                    pairs[key] = [i, j]
        self.sweep(step)
        x, y = [sum(k*self.top[u+j] for k, u in terms) for j in (0, 1)]
        return any(x+a == s and y+b == t for (t, s), (a, b) in pairs.items())

    def run(self, digits, proof=None):
        try:
            size = self.mount(iter(digits))
            if proof is None:
                self.phase = "短除起点"
                self.seed(size)
                for adjust, dst in [(0, 16), (-1, 2), (1, 18), (-1, None)]:
                    self.segment([0], adjust)
                    if dst is not None:
                        self.phase = "检查点"
                        self.copy([(dst, 0)])
            else:
                tape = iter(proof)
                self.phase = "输入"
                self.field(0, tape)
                self.field(2, tape)
                if self.get(tape) is not None:
                    self.finish(False)
                self.segment([0, 2], -1)
            # 半迹 u,v 上，(4u-2v)^2+3(2v)^2-12 为完整圆锥式的四倍。
            guard = not self.zero([(2, 0), (2, 2)], 3)
            self.gate([(0, [(4, 0), (-2, 2), 0], None, 1, 0),
                       (2, [(2, 2), 0], None, 1, 0)])
            valid = self.zero([(1, 0), (3, 2)], -12)
            if proof is None and guard and valid:
                # 先把检查点转到闲置槽，避免输出倒计时覆盖下一字段。
                self.phase = "输出"
                self.copy([(0, 18), (2, 16)])
                for pos in (0, 2):
                    self.phase = "全迹"
                    self.gate_linear(pos)
                    self.canonical(pos)
                    self.phase = "输出"
                    self.field(pos)
            self.finish(guard and valid)
        except Stop as stopped:
            assert self.halt == 1 and self.push-self.pop == len(self.a)+len(self.b)
            return stopped.args[0]

    def gate_linear(self, pos):
        c = [0, 0]
        def step(row, first):
            for j in range(2):
                c[j], row[pos+j] = divmod(2*row[pos+j]+c[j], 6)
        self.sweep(step)
        for j in range(2):
            self.top[pos+j] = 2*self.top[pos+j]+c[j]

    def report(self):
        return (self.batches, self.rounds, self.push, self.pop, self.peak,
                self.read, self.write, self.push+self.pop+self.read+self.write+self.halt)
