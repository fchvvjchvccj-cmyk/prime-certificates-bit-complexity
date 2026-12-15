"""从五轨帧逐位装载并行卷积的输入。系数来自调用者，生成和认证费用另计。"""

from .lucas_sweep import Trace, _pass


def costs(k, h, d, columns):
    """仅计算长度与观察器通过的路径，停机或其他后继另计。"""
    if min(k, h, d) <= 0 or columns < d:
        raise ValueError("列宽、槽数或输入输出长度无效")
    width = h*(3*k+1)+k+2
    loader = (5*k+2)*d + 2*(k+1)*d + (width+1)*columns + 4
    backend = (columns+2)*(4*(width+1)*columns+4)
    return loader, backend


def replay(k, d, columns, rounds, n, x, f, g, *, actual=None, valid=True):
    """检查模数、两个标志、零工作轨、向量和尾栈。返回装载结果和读写次数。"""
    h = len(f)
    costs(k, h, d, columns)
    if actual is None:
        actual = d
    if actual < 0 or min(n, x) < 0 or max(n, x) >= 1 << (k*actual):
        raise ValueError("输入无法装入给定长度")
    if len(g) != h or not 0 < rounds < columns:
        raise ValueError("向量或轮数无效")
    if any(v < 0 or v >= 1 << (k*columns) for v in (*f, *g)):
        raise ValueError("测试系数超出帧宽")
    mask = (1 << k)-1

    def digit(v, i):
        return f"{(v >> (k*i)) & mask:0{k}b}"

    left, right = list("10100"), list("01101")
    a, b = left.copy(), right.copy()
    a.append("0")
    for i in reversed(range(actual)):
        word = "0"*(2*k) + digit(n, i) + digit(x, i) + "0" + digit(x, i)
        a.extend(reversed(word))
        a.append("1")

    trace = Trace()
    _pass(a, b, 5*k+1, lambda w: w[2*k:3*k], False, trace, output_width=k)
    if a != left:
        raise ArithmeticError("去程越过栈底")
    if actual != d or not valid:
        return False, trace

    # 先压帧尾和额外高列，低列从 B 的模数轨还原，未重复搬运整张宽帧。
    a.append("0")
    trace.put_a += 1
    for i in reversed(range(columns)):
        mod = "0"*k
        if i < d:
            if b.pop() != "1":
                raise ArithmeticError("模数轨提前结束")
            mod = "".join(b.pop() for _ in range(k))[::-1]
            trace.get_b += k+1
        cells = "".join(digit(v, i)+digit(w, i)+"0"*(k+1) for v, w in zip(f, g))
        row = cells + mod + str(int(i == 0)) + str(int(i == columns-rounds))
        a.extend(reversed(row))
        a.append("1")
        trace.put_a += len(row)+1
    trace.get_b += 1
    if b.pop() != "0" or b != right:
        raise ArithmeticError("模数轨终止位或 B 栈底不符")

    # 独立按低位到高位消费输出，以下验算不计入装载时钟。
    def read():
        return int("".join(a.pop() for _ in range(k)), 2)

    first, second = [0]*h, [0]*h
    modulus = mark = stop = 0
    for i in range(columns):
        if a.pop() != "1":
            raise ArithmeticError("宽帧列标志损坏")
        for j in range(h):
            first[j] |= read() << (k*i)
            second[j] |= read() << (k*i)
            if read() or a.pop() != "0":
                raise ArithmeticError("累加器或槽标志未清零")
        modulus |= read() << (k*i)
        mark |= int(a.pop()) << i
        stop |= int(a.pop()) << i
    if a.pop() != "0" or a != left:
        raise ArithmeticError("宽帧终止位或 A 栈底不符")
    if (first, second, modulus, mark, stop) != (list(f), list(g), n, 1, 1 << (columns-rounds)):
        raise ArithmeticError("并行输入与目标不符")
    return True, trace
