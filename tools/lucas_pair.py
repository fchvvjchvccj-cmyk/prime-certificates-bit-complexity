"""固定深度的逐列蒙哥马利流水。深度二对应 LucasPair，其他深度供实验。"""

from dataclasses import dataclass


def paired_cost(k, columns, length, depth=2):
    """只含连续平方和控制带读取，不含外部装帧。"""
    if min(k, columns, length, depth) < 1:
        raise ValueError("参数必须为正")
    trips = (columns+depth-1)//depth
    return length * (trips*((12*k+8)*columns+4)+1)


@dataclass
class _Stage:
    part: int
    gain: int
    carry: int = 0
    mark: bool = False
    pending: tuple | None = None

    def send(self, cell, k, mask):
        _, y, p, z, hot = cell
        val = self.carry + z + self.part*y + self.gain*p
        self.carry = val >> k
        if self.carry >= 2*(mask+1):
            raise ArithmeticError("进位越界")
        out = (0, y, p, val & mask, self.mark)
        self.mark = hot
        return out

    def feed(self, raw):
        """当前列的低块为前一列补齐右移后的累积量。"""
        previous = self.pending
        # 下一列到来后，第二级必会启动，此后只保留延迟列的操作数、模数和标记。
        self.pending = raw if previous is None else (0, raw[1], raw[2], 0, raw[4])
        if previous is None:
            return None
        _, y, p, _, hot = previous
        return (0, y, p, raw[3], hot)


def _sweeps(a, b, k, depth, trace, encode, decode, monitor, sweep, *, bridge=False, group=None):
    """所有循环边界由标记和局部控制决定，不接收列数或轮号。"""
    if depth < 1:
        raise ValueError("融合深度必须为正")
    if bridge and (depth != 2 or (monitor is not None and monitor.separate)):
        raise ValueError("跨平方只接入双级流水及回程内检查")
    width = 3*k + 1
    radix = 1 << k
    mask = radix-1
    picked = None
    trips = 0
    while True:
        stages = []
        goal = depth if picked is None else len(picked)

        # 剩余一个块时，决定是否把它与下一次平方的首块合并。
        cross = False
        if bridge and goal == 1:
            trace.get_b += 1
            cross = b.pop() == "1"
            if cross:
                goal = 2

        if group is not None:
            group(goal)

        def forward(word):
            cell = decode(word)
            current_y = cell[1]
            for j in range(goal):
                if cross and j == 1:
                    cell = (0, cell[3], cell[2], 0, False)
                if j == len(stages):
                    _, y, p, z, hot = cell
                    if cross and j == 1:
                        part = y
                        cell = (0, y, p, 0, True)
                    else:
                        part = current_y if picked is None else picked[j]
                    if picked is None and j == 0:
                        cell = (0, y, p, z, True)
                    gain = (-(z+part*y)*pow(p, -1, radix)) & mask
                    stages.append(_Stage(part, gain))
                stage = stages[j]
                raw = stage.send(cell, k, mask)
                if j+1 == goal:
                    return encode(*raw)
                cell = stage.feed(raw)
                if cell is None:
                    # 保持每列的读写长度。这个占位列最终不会成为结果。
                    return word
            raise ArithmeticError("无活跃级")

        sweep(a, b, width, forward, False, trace)
        # 栈顶转向时补齐有限控制中的尾列。列数小于深度时，末级首列也未发出。
        queue = [] if len(stages) == goal else [stages[-1].pending]
        for j, stage in enumerate(stages[:-1]):
            if stage.mark != cross:
                raise ArithmeticError("组内提前结束")
            _, y, p, _, hot = stage.pending
            cell = (0, y, p, stage.carry & mask, hot)
            if cross:
                cell = (0, stage.carry & mask, p, 0, False)
            for s in stages[j+1:-1]:
                cell = s.feed(s.send(cell, k, mask))
            queue.append(stages[-1].send(cell, k, mask))
        final = stages[-1].mark
        carry = stages[-1].carry & mask
        # 转向已得到最高列与最终进位，释放去程乘加状态。
        stages.clear()
        above = []
        following = None

        def backward(word):
            nonlocal following, carry
            queue.insert(0, decode(word))
            _, y, p, z, hot = queue.pop()
            if final:
                out = encode(0, carry, p, 0, False)
                if monitor is not None and not monitor.separate:
                    monitor.push(carry, p)
            else:
                out = encode(0, y, p, carry, hot)
                if cross and monitor is not None:
                    # 已经开始下一平方，但第一轨仍是刚算完的根。
                    monitor.push(y, p)
                if hot:
                    following = [y, *above]
                above.insert(0, y)
                del above[depth-1:]
            carry = z
            return out

        sweep(b, a, width, backward, True, trace)
        trips += 1
        if bridge and (cross or final):
            again = cross
            if final and goal == 2:
                trace.get_b += 1
                again = b.pop() == "1"
            if monitor is not None and monitor.finish():
                monitor.dirty = cross
                monitor.more = again
                return trips
            if not again:
                return trips
            if final:
                picked = None
                continue
        elif final:
            return trips
        if not following:
            raise ArithmeticError("丢失下一组标记")
        picked = following
