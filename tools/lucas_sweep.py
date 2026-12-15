"""三轨、四轨双栈重放与 Lucas 计划分段。只用于公开输入的正确性和计数实验。"""

from dataclasses import dataclass
from math import gcd

from .lucas_pair import _sweeps, paired_cost


def cost(k, columns, length, *, compact=True):
    """三轨含每次循环的一次 getB，四轨只计算逐次独立的模乘。"""
    if min(k, columns, length) < 1:
        raise ValueError("块宽、列数和平方数必须为正")
    tracks = 3 if compact else 4
    return length * ((4*tracks*k + 8)*columns**2 + 4*columns + int(compact))


@dataclass
class Trace:
    get_a: int = 0
    put_b: int = 0
    get_b: int = 0
    put_a: int = 0

    @property
    def total(self):
        return self.get_a + self.put_b + self.get_b + self.put_a


def _pass(src, dst, width, transform, reverse, trace, *, output_width=None):
    """栈顶在列表尾端。正向逐位弹出，回程按列翻转输入和输出。"""
    reads = writes = 0
    dst.append("0")
    writes += 1
    while True:
        marker = src.pop()
        reads += 1
        if marker == "0":
            break
        buf = []
        for _ in range(width):
            buf.append(src.pop())
            reads += 1
        word = "".join(buf)
        output = transform(word[::-1] if reverse else word)
        if len(output) != (width if output_width is None else output_width):
            raise ArithmeticError("输出列宽与约定不符")
        for bit in reversed(output) if reverse else output:
            dst.append(bit)
            writes += 1
        dst.append("1")
        writes += 1
    if reverse:
        trace.get_b += reads
        trace.put_a += writes
    else:
        trace.get_a += reads
        trace.put_b += writes


def cache_cost(k, columns, length, cache):
    """固定前缀跨整段驻留。含首尾装卸、剩余列往返、帧尾和控制带。"""
    if min(k, length) < 1 or columns < 2 or not 0 <= cache <= columns:
        raise ValueError("驻留列数必须在零和总列数之间，总列数至少为二")
    span = (3*k+2)*cache
    return 2*span + ((columns*length+1)//2)*((12*k+8)*(columns-cache)+4) + length


def _resident(a, b, k, trace, encode, decode, count, thin, monitor, local_clean):
    """只读写一次低位前缀。高位仍按真实位序搬运，零列也有帧尾。"""
    width = 3*k+1
    low = []
    for _ in range(count):
        if a.pop() != "1":
            raise ArithmeticError("前缀标记缺失")
        low.append("".join(a.pop() for _ in range(width)))
        trace.get_a += width+1

    paired = False

    def group(goal):
        nonlocal paired
        paired = goal == 2

    def visit(src, dst, size, transform, reverse, paid):
        if reverse:
            _pass(src, dst, size, transform, True, paid)
            if thin and paired:
                data = low[0]
                low[:1] = ['0'*width, data[:-1]+'0'*k+data[-1]]
            elif thin:
                data = low[0]
                low[0] = data[:-1]+'0'*k+data[-1]
            for i in reversed(range(count)):
                low[i] = transform(low[i])
        else:
            for i in range(count):
                low[i] = transform(low[i])
            if thin and paired:
                # 低端占位列和第二列的累积轨不会影响回写和分支。
                low[:2] = [low[1][:2*k]+low[1][-1]]
            elif thin:
                # 单轮回扫只把最低列累积块写入已失效的末进位。
                low[0] = low[0][:2*k]+low[0][-1]
            _pass(src, dst, size, transform, False, paid)

    trips = _sweeps(a, b, k, 2, trace, encode, decode, monitor, visit, bridge=True, group=group)
    if local_clean and monitor.dirty:
        # 低位仍在控制器内，清掉累积块和标记。栈上只有高位后缀。
        def scrub(word):
            return word[:2*k] + "0"*(k+1)

        low[:] = [scrub(word) for word in low]
        _pass(a, b, width, scrub, False, trace)
        _pass(b, a, width, lambda word: word, True, trace)
    for word in reversed(low):
        a.extend(reversed(word))
        a.append("1")
        trace.put_a += width+1
    return trips


def replay(x, n, k, columns, length=1, *, compact=True, monitor=None, depth=None,
           bridge=False, cache=0, thin=False, inspect_start=False, local_clean=False):
    """输入输出都是冗余蒙哥马利代表。四轨对照不收取两次模乘间的整理费用。"""
    if min(k, columns, length, n) < 1 or n % 2 == 0 or not 0 <= x < 2*n:
        raise ValueError("要求正奇模数、合法冗余代表、正块宽、正列数与正段长")
    if 4*n > 1 << (k*columns):
        raise ValueError("列数不足")
    if thin and cache < 2:
        raise ValueError("压缩程序要求至少两列驻留")
    if cache and (not bridge or columns < 2 or not 0 < cache <= columns):
        raise ValueError("驻留要求启用跨平方、至少两列且前缀不超过帧长")
    stop_mode = bridge and monitor is not None
    if local_clean and (not stop_mode or not monitor.clean):
        raise ValueError("局部恢复要求启用跨平方检查并清带")
    if inspect_start and not stop_mode:
        raise ValueError("起点检查要求跨平方监视器")
    if stop_mode and (not thin or monitor.separate):
        raise ValueError("跨平方检查要求压缩驻留及回程内检查")
    if bridge:
        if not compact or depth not in (None, 2):
            raise ValueError("跨平方仅支持双轮三轨布局")
        depth = 2
        bridge = columns > 1
    if monitor is not None:
        if not compact:
            raise ValueError("回扫检查只接入三轨布局")
        monitor.start(k, columns, n, length)
    radix = 1 << k
    mask = radix-1
    width = (3 if compact else 4)*k + 1
    trace = Trace()

    def encode(u, y, p, z, hot):
        first = "" if compact else f"{u:0{k}b}"
        return first + f"{y:0{k}b}{p:0{k}b}{z:0{k}b}{int(hot)}"

    def decode(w):
        digits = [int(w[j:j+k], 2) for j in range(0, width-1, k)]
        return [*([0] if compact else []), *digits, w[-1] == "1"]

    def frame(v):
        cells = []
        for j in range(columns):
            y = (v >> (j*k)) & mask
            cells.append("1"+encode(y, y, (n >> (j*k)) & mask, 0, not compact and j == 0))
        return list(("".join(cells)+"0")[::-1])

    # 栈底哨兵位不参与计费。B 栈另放循环带，只在三轨模式下读取。
    left, right = list("0101"), list("10110")
    a = left + frame(x)
    b = right + (list("0"+"1"*(length-1)) if compact else [])
    if stop_mode:
        monitor.dirty = monitor.more = False
        monitor.initial = None
        if inspect_start:
            def initial(word):
                _, y, p, _, _ = decode(word)
                monitor.push(y, p)
                return word

            _pass(a, b, width, lambda word: word, False, trace)
            _pass(b, a, width, initial, True, trace)
            hit = monitor.finish()
            monitor.initial = monitor.events.pop()
            if hit:
                if a != left + frame(x) or b != right + monitor.unread:
                    raise ArithmeticError("起点检查改变了输入")
                monitor.more = True
                return x, trace

    while True:
        if depth is not None:
            if not compact:
                raise ValueError("跨轮融合只支持三轨布局")
            if cache:
                trips = _resident(a, b, k, trace, encode, decode, cache, thin, monitor, local_clean)
            else:
                trips = _sweeps(a, b, k, depth, trace, encode, decode, monitor, _pass, bridge=bridge)
            used = len(monitor.events) if stop_mode else length
            expected = (columns*used+1)//2 if bridge else (columns+depth-1)//depth
            if trips != expected:
                raise ArithmeticError("融合往返数错误")
        else:
            seed, picked = True, 0
            rounds = 0
            while True:
                rounds += 1
                if rounds > columns:
                    raise ArithmeticError("未检测到末轮")
                fresh, mark, carry, prior = True, False, 0, 0
                part = gain = 0

                def forward(word):
                    nonlocal fresh, part, gain, carry, mark
                    u, y, p, z, hot = decode(word)
                    if fresh:
                        part = (y if seed else picked) if compact else u
                        hot = hot or (compact and seed)
                        gain = (-(z+part*y)*pow(p, -1, radix)) & mask
                        fresh = False
                    val = carry + z + part*y + gain*p
                    carry = val >> k
                    if carry >= 2*radix:
                        raise ArithmeticError("进位越界")
                    out = encode(u, y, p, val & mask, mark)
                    mark = hot
                    return out

                def backward(word):
                    nonlocal carry, prior
                    u, y, p, z, hot = decode(word)
                    if compact and mark:
                        out = encode(0, carry & mask, p, 0, False)
                        if monitor is not None and not monitor.separate:
                            monitor.push(carry & mask, p)
                    else:
                        out = encode(prior, y, p, carry & mask, hot)
                    prior = (y if hot else prior) if compact else u
                    carry = z
                    return out

                _pass(a, b, width, forward, False, trace)
                _pass(b, a, width, backward, True, trace)
                if mark:
                    break
                picked, seed = prior, False
            if rounds != columns:
                raise ArithmeticError("提前终止")
        if monitor is not None and monitor.separate:
            def inspect(word):
                _, z, p, _, _ = decode(word)
                monitor.push(z, p)
                return word

            _pass(a, b, width, lambda word: word, False, trace)
            _pass(b, a, width, inspect, True, trace)
        if compact and not bridge:
            trace.get_b += 1
            again = b.pop() == "1"
            stop = monitor is not None and monitor.finish()
            if again and not stop:
                continue
            if monitor is not None:
                if monitor.clean and again:
                    # 命中时已读过一个真位，保留判定并弹出剩余位直至终止符。
                    while True:
                        trace.get_b += 1
                        if b.pop() == "0":
                            break
                elif not monitor.clean:
                    right = right + monitor.unread
        dirty = False
        if stop_mode:
            dirty = monitor.dirty
            if monitor.more != (used < length) or dirty != (used < length and bool(used*columns % 2)):
                raise ArithmeticError("出口标志错误")
            if monitor.clean:
                if local_clean:
                    dirty = False
                if monitor.more:
                    while True:
                        trace.get_b += 1
                        if b.pop() == "0":
                            break
                if dirty:
                    def scrub(word):
                        _, y, p, _, _ = decode(word)
                        return encode(0, y, p, 0, False)

                    _pass(a, b, width, scrub, False, trace)
                    _pass(b, a, width, lambda word: word, True, trace)
                    dirty = False
            else:
                right = right + monitor.unread
        # 外部检查最终栈，不计入机器执行时间。
        raw = "".join(a[len(left):][::-1])
        if a[:len(left)] != left or b != right or len(raw) != columns*(width+1)+1 or raw[-1] != "0":
            raise ArithmeticError("栈底或帧尾损坏")
        result = partial = 0
        for j in range(columns):
            off = j*(width+1)
            u, y, p, z, hot = decode(raw[off+1:off+1+width])
            if raw[off] != "1" or u or p != ((n >> (j*k)) & mask) or hot != (dirty and j == 1):
                raise ArithmeticError("终态列损坏")
            if (compact and z and not dirty) or (not compact and y != ((x >> (j*k)) & mask)):
                raise ArithmeticError("终态轨道损坏")
            result |= (y if compact else z) << (j*k)
            partial |= z << (j*k)
        if dirty:
            product = (result & mask)*result
            gain = (-product*pow(n, -1, radix)) & mask
            if partial != (product+gain*n) >> k:
                raise ArithmeticError("跨界首步累积轨不符")
        if not compact and length > 1:
            length -= 1
            x = result
            a = left + frame(x)
            continue
        if result >= 2*n:
            raise ArithmeticError("输出越界")
        return result, trace


def segments(plan):
    """只吞并紧接前项的平方。被后续节点或证书检查引用的中间量必须保留。"""
    last = {plan.half: len(plan.parents)+2}
    for _, i, j, _ in plan.tests:
        last[i] = last[j] = len(plan.parents)+2
    for out, (i, j) in enumerate(plan.parents, 2):
        if not (0 < i < out and 0 < j < out):
            raise ValueError("非法加法链")
        for src in (i, j):
            last[src] = max(last.get(src, 0), out)
    out = 2
    while out < len(plan.parents)+2:
        i, j = plan.parents[out-2]
        end = out
        if i == j:
            while (end < len(plan.parents)+1 and last.get(end) == end+1
                   and plan.parents[end-1] == (end, end)):
                end += 1
        yield end, i, j, end-out+1
        out = end+1


def check_plan(plan, base, k, *, compact=True, depth=None, bridge=False, cache=0, thin=False):
    """逐段验证蒙哥马利输出。段外模乘和检查由宿主执行，不计入双栈账单。"""
    n = plan.modulus
    if k <= 0 or n <= 0 or n % 2 == 0:
        raise ValueError("要求正块宽和正奇模数")
    columns = (n.bit_length()+2+k-1)//k
    r = pow(2, k*columns, n)
    inv = pow(r, -1, n)
    values = {0: 1, 1: base % n}
    lengths = []
    paid = 0
    for end, i, j, length in segments(plan):
        if i != j:
            values[end] = values[i]*values[j] % n
            continue
        lengths.append(length)
        z, trace = replay(values[i]*r % n, n, k, columns, length, compact=compact,
                          depth=depth, bridge=bridge, cache=cache, thin=thin)
        values[end] = z*inv % n
        if values[end] != pow(values[i], 1 << length, n):
            raise ArithmeticError("平方段的结果错误")
        if bridge and columns > 1:
            expected = cache_cost(k, columns, length, cache)
        elif depth is None:
            expected = cost(k, columns, length, compact=compact)
        else:
            expected = paired_cost(k, columns, length, depth)
        if trace.total != expected:
            raise ArithmeticError("平方段的计费错误")
        paid += trace.total
    valid = values[plan.half] == n-1 and all(
        gcd(values[i]-sign*values[j], n) == 1 for _, i, j, sign in plan.tests)
    return valid, lengths, paid
