"""穷举正确的双栈配对，独立检查时间段拼接。字母正数为压栈，负数为弹栈。"""
from collections import defaultdict
from itertools import product


def histories(n, stack=(0, 0)):
    if sum(stack) > n:
        return
    if not n:
        yield ()
        return
    for i in range(2):
        for delta in (1, -1):
            if stack[i]+delta < 0:
                continue
            nxt = list(stack)
            nxt[i] += delta
            for tail in histories(n-1, tuple(nxt)):
                yield (delta*(i+1),)+tail


def signature(blocks, colors):
    # 固定最高层的红蓝段交替，页内同色边只保留是否存在。
    s = [[], []]
    support, crossings = set(), []
    for i, block in enumerate(blocks):
        for letter in block:
            page = abs(letter)-1
            if letter > 0:
                s[page].append(i)
                continue
            if not s[page]:
                return None
            j = s[page].pop()
            if j != i:
                edge = (j, i, page)
                support.add(edge)
                if colors[i] != colors[j]:
                    crossings.append(edge)
    if any(s):
        return None
    return frozenset(support), tuple(sorted(crossings))


def check():
    # 每个单色段只放一页或两页中的任意非空指令序列，长度不作为索引。
    groups = defaultdict(lambda: [set(), set()])
    cuts = (0, 1, 0, 1)
    for n in (4, 6, 8, 10):
        for w in histories(n):
            for i in range(1, n-2):
                for j in range(i+1, n-1):
                    for k in range(j+1, n):
                        b = w[:i], w[i:j], w[j:k], w[k:]
                        sig = signature(b, cuts)
                        assert sig is not None
                        r, s = groups[sig]
                        r.add(b[::2])
                        s.add(b[1::2])
    count = changed = 0
    for key, (r, s) in groups.items():
        for (a, c), (b, d) in product(r, s):
            assert signature((a, b, c, d), cuts) == key
            count += 1
            changed += len(a+b+c+d) > 10
    # 支撑不能省略。两原轨迹皆为合法括号词，交错拼接后却改变同色配对。
    x = ((1,), (2, -2), (-1,), (2, -2))
    y = ((2, -2), (1,), (2, -2), (-1,))
    z = (x[0], y[1], x[2], y[3])
    assert signature(x, cuts)[1] == signature(y, cuts)[1] == ()
    assert signature(z, cuts)[1]
    assert changed
    print("分组、拼接、超出原长度的拼接", len(groups), count, changed)


if __name__ == "__main__":
    check()
