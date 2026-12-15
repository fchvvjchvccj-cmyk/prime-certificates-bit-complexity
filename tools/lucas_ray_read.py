"""用逐动作栈、未来弹出桶和逐段拼接三种方式核对检查点的可见字。"""
from collections import defaultdict
from itertools import combinations, product

from lucas_blend_splice import histories, signature


def views(blocks):
    stacks = [[], []]
    dest = {}
    snapshots = []
    for i, block in enumerate(blocks):
        for j, op in enumerate(block):
            s = stacks[abs(op)-1]
            if op > 0:
                s.append((i, j))
            else:
                dest[s.pop()] = i
        snapshots.append(tuple(tuple(s) for s in stacks))
    assert not any(stacks)
    for cut, pair in enumerate(snapshots):
        for page, s in enumerate(pair):
            seq = sorted(s, key=lambda x: (x[0], -dest[x], x[1]))
            assert tuple(seq) == s
            assert all(i <= cut < dest[i, j] for i, j in s)
    return snapshots


def visible(pair, cap):
    # 从栈顶起取前 cap 个，之后用每个源段贡献的长度复原颜色。
    return tuple(tuple(reversed(page[-cap:])) for page in pair)


def run():
    colors = (0, 1, 0, 1)
    data = defaultdict(lambda: [set(), set()])
    raw = count = changed = 0
    for n in (4, 6, 8):
        for w in histories(n):
            for i, j, k in combinations(range(1, n), 3):
                blocks = w[:i], w[i:j], w[j:k], w[k:]
                sig = signature(blocks, colors)
                snap = views(blocks)
                raw += 1
                for cut in range(3):
                    for cap in (1, 2, 8):
                        pair = visible(snap[cut], cap)
                        shape = tuple(tuple(a for a, _ in page) for page in pair)
                        left, right = data[sig, cut, cap, shape]
                        left.add((blocks[::2], pair))
                        right.add((blocks[1::2], pair))
    for (sig, cut, cap, shape), sides in data.items():
        for ((a, c), u), ((b, d), v) in product(*sides):
            blocks = a, b, c, d
            assert signature(blocks, colors) == sig
            actual = visible(views(blocks)[cut], cap)
            predicted = tuple(tuple((u, v)[colors[i]][page][j] for j, i in enumerate(row))
                              for page, row in enumerate(shape))
            assert actual == predicted
            count += 1
            changed += len(a+b+c+d) > 8
    assert changed
    print("原分段、记录、拼接、超长拼接", raw, len(data), count, changed, flush=True)


if __name__ == "__main__":
    run()
