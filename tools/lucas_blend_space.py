"""用已证明的主元乘积关系化简后续相消。保留的是必要条件。"""
from functools import lru_cache
import sys


def investigate(target, budget, allowed=None):
    # 短索引对按大端在前，规则只向严格低次的项展开。仿射单项无需保存。
    paths = set()
    @lru_cache(48000)
    def walk(degrees, rules, money, history):
        if allowed is not None and degrees not in allowed:
            return
        M = max(degrees)
        if target in degrees:
            paths.add(degrees if allowed is None else history)
            return
        if M << (money//2) < target:
            return
        rel = {pivot: rest for pivot, rest in rules}
        for i in degrees:
            for j in degrees:
                if j > i:
                    continue
                # 同次的普通乘也按二放宽。以下只用线性包，不依赖平方秩。
                rem = money-2-(i != j)
                if rem < 0 or max(i+j, M) << (rem//2) < target:
                    continue
                top = (i, j)
                terms = set()
                for a in degrees:
                    if a > i:
                        continue
                    for b in degrees:
                        if b <= min(a, j) and (a, b) != top:
                            terms.update(rel.get((a, b), ((a, b),)))
                if i+j not in degrees:
                    insert = [(i+j, top, tuple(sorted(terms)))]
                else:
                    terms.update(rel.get(top, (top,)))
                    insert = []
                    # 只有最高剩余次数唯一时，才给它建立新消元规则。
                    while terms:
                        t = max(map(sum, terms))
                        options = [p for p in terms if sum(p) == t]
                        if t in degrees or len(options) != 1:
                            insert.extend((k, None, ()) for k in range(2, t) if k not in degrees)
                            break
                        term = options[0]
                        terms.remove(term)
                        insert.append((t, term, tuple(sorted(terms))))
                for t, lead, rest in insert:
                    if max(M, t) << (rem//2) < target:
                        continue
                    rs = rules
                    if lead is not None:
                        # 完成前向替换，保证每条规则右侧只有尚无主元的乘积。
                        update = [(p, tuple(sorted((set(rhs)-{lead}) | set(rest)))
                                   if lead in rhs else rhs) for p, rhs in rules]
                        rs = tuple(update+[(lead, rest)])
                    steps = history+((t, i, j),) if allowed is not None else ()
                    walk(degrees+(t,), rs, rem, steps)

    walk((1,), (), budget, ())
    print(target, budget, walk.cache_info(), len(paths), flush=True)
    walk.cache_clear()
    for row in sorted(paths):
        print(*row)
    return paths


def typed(n, b):
    paths = investigate(n, b)
    # 用上次完整的必要路径剪枝，第二次不再合并输入次数不同的前缀。
    return investigate(n, b, {ds[:i] for ds in paths for i in range(1, len(ds)+1)})


def classify(h):
    assert len(h) == 11
    if h[-1] == (343, 256, 87):
        t, a, b = next(u for u in h if u[0] == 87)
        assert a == b and a in (64, 128)
        assert all(i == j for _, i, j in h[:-1])
        others = [v for v, _, _ in h if v not in (343, 87) and v & (v-1)]
        assert len(others) == 1 and others[0] in (48, 65, 66, 68, 72, 80, 96)
        if a == 64:
            assert others == [48]
        return "八十七"
    if (151, 192, 192) in h:
        assert h[-1] == (343, 192, 192) and (192, 128, 64) in h
        return "一百五十一"
    if h[-1] in ((343, 384, 384), (343, 320, 320)):
        assert h[-3][1] != h[-3][2] and h[-2][1] == h[-2][2] == h[-1][1]
        return "越界平方"
    if h[-1] == (343, 384, 128):
        assert h[-3:-1] == ((512, 256, 256), (384, 256, 256))
        return "末乘"
    assert {v for v, _, _ in h} == {2, 4, 8, 16, 32, 64, 128, 192, 256, 343,
                                      512 if h[-1][1:] == (256, 256) else 384}
    assert h[-1][1:] in ((256, 256), (256, 128), (192, 192))
    return "三百八十四次相消"


if __name__ == "__main__":
    for pair in sys.argv[1:]:
        n, b = map(int, pair.split("/"))
        if (n, b) == (343, 23):
            from collections import Counter
            rows = typed(n, b)
            print(Counter(map(classify, rows)))
            assert len(rows) == 46
        elif n == 49 and b <= 16:
            assert len(typed(n, b)) == {15: 1, 16: 12}[b]
        else:
            investigate(n, b)
