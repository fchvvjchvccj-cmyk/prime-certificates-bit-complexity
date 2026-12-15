"""按冻结 Code 的八类指令运行。控制表只由当前地址和固定 K 决定，栈顶是列表末端。"""

from collections import deque
from functools import lru_cache
from itertools import product

from experiment import require
from reached import cm

STOP, INPUT, COIN, PUT_A, GET_A, PUT_B, GET_B, OUTPUT = range(8)
NO, YES = ("halt", False), ("halt", True)


def branch(op, none, zero, one):
    return op, False, (none, zero, one)


def go(op, bit, dest):
    return op, bool(bit), (dest, dest, dest)


def stop(accept):
    return go(STOP, accept, NO)


def bits(n: int, length: int) -> tuple[bool, ...]:
    return tuple(bool((n >> i) & 1) for i in range(length))


def number(word: tuple[bool, ...]) -> int:
    return sum(1 << i for i, b in enumerate(word) if b)


def run(program, x, cert, limit, start=("start",), generator=False, collect=False):
    """每轮执行一条确定的指令。coins 模式在空选择带与多余尾串上没有成功停机结果。"""
    counts = [0] * 8
    a, b, out = [], [], []
    code, i, j = start, 0, 0
    log = [] if collect else None
    for t in range(1, limit + 1):
        op, bit, jump = program(code)
        if log is not None:
            log.append((code, op))
        counts[op] += 1
        v = None
        if op == STOP:
            if generator and j != len(cert):
                return None
            return bool(bit), t, counts, tuple(out), log
        if op == INPUT:
            if i < len(x):
                v = x[i]
                i += 1
        elif op == COIN:
            if j < len(cert):
                v = cert[j]
                j += 1
            elif generator:
                return None
        elif op == PUT_A:
            a.append(bit)
        elif op == GET_A:
            v = a.pop() if a else None
        elif op == PUT_B:
            b.append(bit)
        elif op == GET_B:
            v = b.pop() if b else None
        elif op == OUTPUT:
            out.append(bit)
        else:
            raise ValueError("不存在的指令")
        code = jump[0 if v is None else 1 + int(v)]
    return None


def reachable(program, start=("start",), cap=200000):
    """在小块宽下枚举闭合的跳转表，包括读空位时的跳转。"""
    queue, seen = deque([start]), {start}
    while queue:
        pc = queue.popleft()
        op, bit, jump = program(pc)
        require(op in range(8) and isinstance(bit, bool) and len(jump) == 3, "状态表不合法")
        for dest in jump if op in (INPUT, COIN, GET_A, GET_B) else jump[:1]:
            if dest not in seen:
                seen.add(dest)
                queue.append(dest)
        require(len(seen) <= cap, "枚举超过预设测试上限")
    return len(seen)


def product_table(k):
    """只有固定宽的局部状态。低位优先读入目标，各列证书依次给 x、y 的一块。"""
    require(k > 0, "块宽必须为正")
    m, mask = 4*k+1, (1 << k)-1
    initial = (0, 0, 0, False, True, False, False)

    def next_round(g):
        digit, carry, last, final, agree, lost, excess = g
        over = excess or (lost and digit != 0) or carry != 0
        if final:
            return YES if agree and not over else NO
        return ("enter", False, (0, 0, 0, False, True, lost or last != 0, over))

    def update(g, word):
        digit, carry, prev, flag, agree, lost, excess = g
        x, y, z, t = (number(word[i*k:(i+1)*k]) for i in range(4))
        if word[-1]:
            digit = x
        v = t + digit*y + carry
        new = digit, v >> k, y, word[-1], agree and (v & mask) == z, lost, excess
        return new, word[:k] + bits(prev, k) + word[2*k:3*k] + bits(v, k) + (flag,)

    @lru_cache(maxsize=32768)
    def table(pc):
        p, *s = pc
        if p == "halt":
            return stop(s[0])
        if p == "start":
            return go(PUT_B, False, ("int", True, ()))
        if p == "int":
            first, pending = s
            def take(v):
                if v is None and not pending:
                    return NO if first else ("eof",)
                z = pending if v is None else pending + (v,)
                if len(z) == k or v is None:
                    return ("pair", first, v is None, z + (False,)*(k-len(z)), ())
                return ("int", first, z)
            return branch(INPUT, take(None), take(False), take(True))
        if p == "pair":
            first, last, z, pending = s
            def take(v):
                xy = pending + (v,)
                if len(xy) == 2*k:
                    return ("load", last, xy + z + (False,)*k + (first, True))
                return ("pair", first, last, z, xy)
            return branch(COIN, NO, take(False), take(True))
        if p == "load":
            last, word = s
            dest = ("load", last, word[1:]) if len(word) > 1 else (
                ("eof",) if last else ("int", False, ()))
            return go(PUT_B, word[0], dest)
        if p == "eof":
            return branch(COIN, ("enter", True, None), NO, NO)
        if p == "enter":
            rev, g = s
            return go(PUT_A if rev else PUT_B, False, ("cell", rev, g))
        if p == "cell":
            rev, g = s
            if not rev:
                end = ("enter", True, g)
            elif g is None:
                end = ("enter", False, initial)
            else:
                end = next_round(g)
            return branch(GET_B if rev else GET_A, end, end, ("rd", rev, g, ()))
        if p == "rd":
            rev, g, buf = s
            def take(v):
                full = buf + (v,)
                if len(full) < m:
                    return ("rd", rev, g, full)
                new, word = (g, full) if rev else update(g, full)
                return ("wr", rev, new, word + (True,))
            zero = take(False)
            return branch(GET_B if rev else GET_A, zero, zero, take(True))
        if p == "wr":
            rev, g, buf = s
            dest = ("wr", rev, g, buf[1:]) if len(buf) > 1 else ("cell", rev, g)
            return go(PUT_A if rev else PUT_B, buf[0], dest)
        raise ValueError("非法地址")
    return table


def ticket(k, columns, x, y):
    return tuple(v for i in range(columns) for num in (x, y) for v in bits(num >> (i*k), k))


def bound(k, b):
    columns = (b+k-1)//k
    return (16*k+8)*columns**2 + (14*k+10)*columns + b + 6


def product_tests():
    table = product_table(1)
    states, tests = reachable(table), 0
    for n in range(1, 16):
        b = n.bit_length()
        x = bits(n, b)
        limit = bound(1, b)
        for length in range(2*b+2):
            for cert in product((False, True), repeat=length):
                v = run(table, x, cert, limit)
                expected = length == 2*b and number(cert[::2]) * number(cert[1::2]) == n
                require(v is not None and v[0] == expected and not v[3], "小输入测试失败")
                require((v[1] == limit) == (length == 2*b), "短串、长串或完整时钟有误")
                tests += 1
    require(run(table, (), (), 8)[0] is False, "零输入意外接受")
    print("单宽乘积 K=1 可达状态", states, "非零穷举", tests, flush=True)
    for k, n, x, y in [(4, 1, 15, 15), (4, 0x11, 0x11, 0xf1),
                        (2, 1, 3, 3), (3, 17, 9, 9), (4, 15, 3, 5),
                        (4, 255, 17, 15), (7, 31, 0, 31)]:
        b = n.bit_length()
        t = bound(k, b)
        v = run(product_table(k), bits(n, b), ticket(k, (b+k-1)//k, x, y), t)
        require(v is not None and v[0] == (x*y == n) and v[1] == t, "检测溢出或尾部填充值失败")
    for b in (2048, 2049):
        k, x = 32, (1 << (b//2))-1
        y = (1 << (b-b//2))-1
        n, t = x*y, bound(k, b)
        require(n.bit_length() == b, "长度错误")
        p = product_table(k)
        cert = ticket(k, (b+k-1)//k, x, y)
        full = run(p, bits(n, b), cert, t)
        require(full is not None and full[0] and full[1] == t and not full[3], "正确乘积未通过")
        require(run(p, bits(n, b), cert, t-1) is None, "提前停机")
        for bad in (cert[:-1], cert + (True,), (not cert[0],) + cert[1:]):
            require(run(p, bits(n, b), bad, t)[0] is False, "错误乘积未拒绝")
        require(3*(t+64*b) <= 2*b*b and t+64*b < cm(b, 0), "计时目标错误")
        print("K=32 位数", b, "证书位", len(cert), "实测", full[1], "指令分布", full[2],
              "V", cm(b, 0), flush=True)


if __name__ == "__main__":
    product_tests()
