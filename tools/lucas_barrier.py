"""奇部为 2^k+1 时的四进制拼接链和独立的半指数素性证书。"""

from functools import lru_cache

from .lucas_flex import LucasPlan


@lru_cache(maxsize=256)
def star_lengths(m):
    """以二进制链保底。在固定搜索预算内尝试更短的星形链，不承诺最短。"""
    if m < 1:
        raise ValueError("拼接长度必须为正")
    binary = [1]
    for digit in bin(m)[3:]:
        binary.append(2*binary[-1])
        if digit == "1":
            binary.append(binary[-1]+1)
    path = [1]
    budget = 4096

    def search(left):
        nonlocal budget
        if not left:
            return path[-1] == m
        if path[-1] >= m or path[-1] << left < m or budget <= 0:
            return False
        budget -= 1
        for x in reversed(path):
            v = path[-1] + x
            if v << (left-1) < m:
                break
            if v <= m:
                path.append(v)
                if search(left-1):
                    return True
                path.pop()
        return False

    for length in range((m-1).bit_length(), len(binary)-1):
        if search(length):
            return tuple(path)
        if budget <= 0:
            break
    return tuple(binary)


def star_plan(r, k, *, both=True):
    """检查 2、3，可附加检查 P=(2^k+1)/3。P 的素性必须独立认证。"""
    if r < 0 or k < 3 or k % 2 == 0:
        raise ValueError("需要非负 r 和至少为 3 的奇数 k")
    p = ((1 << k)+1)//3
    sizes = star_lengths(k//2)
    steps = [(i, i) for i in range(1, r+1)]
    unit = r+1
    slots = {1: unit}
    for x, y in zip(sizes, sizes[1:]):
        delta = y-x
        if delta not in slots:
            raise ArithmeticError("无效的星形链前驱")
        top = slots[x]
        for _ in range(2*delta):
            steps.append((top, top))
            top += 1
        steps.append((top, slots[delta]))
        slots[y] = top+1
    last = slots[k//2]
    # R 是四进制连续的 1。先算 2R+1，再算其三倍。
    steps.extend(((last, last), (last+1, unit), (last+2, last+2), (last+3, last+2)))
    tests = [(3, last+2, 0, -1)]
    if both and p != 3:
        tests.append((p, unit+2, unit, -1))
    plan = LucasPlan((3*p << (r+1))+1, tuple(steps), last+4, tuple(tests))
    if plan.counts != (r+k-1, len(sizes)+1):
        raise ArithmeticError("拼接链计数不符")
    return plan


def proth_plan(r, k):
    """只验证素性见证。未通过时结论未知，不推断合数或底数的完整阶。"""
    if not 1 <= k <= r:
        raise ValueError("半指数素性证书要求 1 ≤ k ≤ r")
    steps = tuple((i, i) for i in range(1, r+k+1)) + ((r+k+1, r+1),)
    return LucasPlan((((1 << k)+1) << (r+1))+1, steps, r+k+2, ())


def match_star(h, odd):
    """根据真实因子列表匹配，绝不丢弃给定的其他因子。"""
    if not odd or odd[0] != 3 or len(odd) > 2 or h.bit_count() != 2:
        return None
    r = (h & -h).bit_length()-1
    k = h.bit_length()-1-r
    if k < 3 or k % 2 == 0 or (len(odd) == 2 and 3*odd[1] != h >> r):
        return None
    return star_plan(r, k, both=len(odd) == 2)
