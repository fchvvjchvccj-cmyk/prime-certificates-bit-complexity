"""同底数多目标求幂。按实际的指数加法数选择分组和窗口。"""

from heapq import heapify, heappop, heappush

_Program = dict[int, tuple[int, int]]


def _windows(n: int, width: int, high_first: bool) -> list[tuple[int, int]]:
    """切出互不重叠的奇数窗口，按位移递增返回。优先高位能缩短平方梯。"""
    result = []
    if high_first:
        while n:
            start = max(0, n.bit_length() - width)
            head = n >> start
            zeros = (head & -head).bit_length() - 1
            result.append((start + zeros, head >> zeros))
            n -= head << start
        result.reverse()
        return result
    while n:
        shift = (n & -n).bit_length() - 1
        digit = (n >> shift) & ((1 << width) - 1)
        result.append((shift, digit))
        n -= digit << shift
    return result


def _plus(code: _Program, x: int, y: int) -> int:
    # 零表示尚未填充的桶，首次放入只需引用已有下标。
    if x and y:
        code.setdefault(x + y, (x, y))
    return x + y


def _ladder(height: int) -> _Program:
    return {1 << (i + 1): (1 << i, 1 << i) for i in range(height)}


def vector_bound(k: int, b: int, s: int) -> int:
    """对至多 b 位的 k 个正指数，按实际窗口数收取连续平方费用。"""
    d = (b + s - 1) // s
    return (d - 1) * s + d + (1 << (s * k)) - 1 - 2 * k


def vector_program(targets: tuple[int, ...], width: int) -> _Program:
    """Sutherland 算法 7.5 的稀疏实现，每个键按位打包一列窗口。"""
    if not targets or min(targets) < 1 or width < 1:
        raise ValueError("联合窗口需要正指数和正宽度")
    height = (max(targets).bit_length() - 1) // width * width
    code = _ladder(height)
    buckets = {}
    queue = []
    mask = (1 << width) - 1

    def push(key, e):
        if key not in buckets:
            heappush(queue, -key)
        buckets[key] = _plus(code, buckets.get(key, 0), e)

    for pos in range(0, height + 1, width):
        key = sum(((t >> pos) & mask) << (i * width) for i, t in enumerate(targets))
        if key:
            push(key, 1 << pos)

    # 两个子键都严格更小，故按打包整数降序处理即可，每个桶只拆一次。
    while queue:
        key = -heappop(queue)
        value = buckets.pop(key)
        low = key & -key
        if low == key:
            if (key.bit_length() - 1) % width == 0:
                continue
            # 只有一个非零坐标且它是偶数，折半不会跨坐标借位。
            low = key // 2
        push(low, value)
        push(key - low, value)
    return code


def _odd_program(targets: tuple[int, ...]) -> _Program:
    """系数写成 2j+1，把奇数桶的后缀和加倍一次，跳过所有空的偶数桶。"""
    bits = max(targets).bit_length()
    best = None
    for width in range(1, min(9, bits.bit_length()) + 1):
        groups = [_windows(t, width, True) for t in targets]
        height = max(g[-1][0] for g in groups)
        cost = height
        for g in groups:
            top = max(d for _, d in g) // 2
            cost += len(g) - 1 + (top + 1 if top else 0)
        if best is None or cost < best[0]:
            best = cost, height, groups
    _, height, groups = best
    code = _ladder(height)
    for g in groups:
        buckets = {}
        for shift, digit in g:
            j = digit // 2
            buckets[j] = _plus(code, buckets.get(j, 0), 1 << shift)
        suffix = weighted = 0
        for j in range(max(buckets), 0, -1):
            suffix = _plus(code, suffix, buckets.get(j, 0))
            weighted = _plus(code, weighted, suffix)
        total = _plus(code, suffix, buckets.get(0, 0))
        _plus(code, total, _plus(code, weighted, weighted))
    return code


def _joint_width(k, b):
    # 只用界选宽度，不分配稠密表。大分叉由树的分组上限控制。
    return min(range(1, max(1, min(12, b.bit_length() + 2) // k) + 1),
               key=lambda s: vector_bound(k, b, s))


def _plan(targets):
    """比较稀疏向量与奇数桶，保留较短的局部程序。"""
    odd = _odd_program(targets)
    if len(targets) == 1:
        return odd
    width = _joint_width(len(targets), max(targets).bit_length())
    joint = vector_program(targets, width)
    return min((joint, odd), key=len)


def _tree(qs: list[int], remainder: int) -> _Program:
    """从最小乘积树出发，逐层比较保留子树和展开为多叉的代价。"""
    code = _odd_program((remainder,))
    if not qs:
        return code
    weights = qs.copy()
    children = {}
    costs = [0] * len(qs)
    plans = {}
    heap = [(q, i) for i, q in enumerate(qs)]
    heapify(heap)
    while len(heap) > 1:
        x, i = heappop(heap)
        y, j = heappop(heap)
        node = len(weights)
        weights.append(x * y)
        children[node] = (i, j)
        heappush(heap, (x * y, node))
        frontier = [i, j]
        best = None
        while True:
            # 每个孩子只乘其他孩子的乘积，所有孩子共用父值的平方表。
            targets = tuple(weights[node] // weights[t] for t in frontier)
            base_cost = sum(costs[t] for t in frontier)
            if best is None or base_cost + (max(targets) - 1).bit_length() < best[0]:
                local = _plan(targets)
                price = len(local) + base_cost
                if best is None or price < best[0]:
                    best = price, tuple(frontier), local
            if len(frontier) >= 8:
                break
            split = max((t for t in frontier if t in children), key=weights.__getitem__, default=None)
            if split is None:
                break
            frontier.remove(split)
            frontier.extend(children[split])
        costs.append(best[0])
        plans[node] = best[1], best[2]

    m = weights[-1] * remainder
    stack = [len(weights) - 1]
    while stack:
        node = stack.pop()
        if node not in plans:
            continue
        parts, local = plans[node]
        start = m // weights[node]
        for e, (x, y) in local.items():
            code.setdefault(start * e, (start * x, start * y))
        stack.extend(parts)
    return code
