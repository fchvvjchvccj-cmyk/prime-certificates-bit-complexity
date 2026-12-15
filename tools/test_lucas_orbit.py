"""连续平方轨道与按位双栈分界消息的独立核对。"""

import random
import unittest
from collections import defaultdict


def run(code, a, b, tape):
    # 下标零为栈顶。保存执行前配置，便于独立生成分界消息。
    pc = 0
    states = []
    while pc < len(code):
        op, bit, jump = code[pc]
        states.append((pc, a, b, tape))
        r = None
        if op == "putA":
            a = (bit,) + a
        elif op == "putB":
            b = (bit,) + b
        elif op == "getA":
            r, a = (a[0] if a else None), a[1:]
        elif op == "getB":
            r, b = (b[0] if b else None), b[1:]
        elif op == "read":
            r, tape = (tape[0] if tape else None), tape[1:]
        else:
            raise AssertionError(op)
        pc = jump[r]
    return states + [(pc, a, b, tape)]


def message(code, states, border):
    # 记录每次从低侧进入高侧后的控制状态。B 上本次压入的位不发。
    entries = old = read = private = 0
    width = len(code).bit_length()
    stream = ""
    empty = False
    for (pc, a, b, tape), (nxt, after, _, _) in zip(states, states[1:]):
        if len(a) > border:
            if len(after) == border:
                entries += 1
                stream += format(nxt, f"0{width}b")
                private = 0
                empty = False
            continue
        op = code[pc][0]
        if op == "putB":
            private += 1
        elif op == "getB":
            if private:
                private -= 1
            elif not empty:
                stream += ("00", "01")[b[0]] if b else "10"
                old += bool(b)
                empty = not b
        elif op == "read":
            read += 1
            stream += ("00", "01")[tape[0]] if tape else "10"
    assert len(stream) <= (width + 2)*entries + 2*old + 2*read
    return stream, entries, old


def replay(code, high, stream):
    # 解码器只取得固定程序、高侧原位串及单个二进制串，不取得运行时间和栈 B。
    border = len(high)
    width = len(code).bit_length()
    offset = 0

    def take(n):
        nonlocal offset
        offset += n
        assert offset <= len(stream)
        return int(stream[offset-n:offset], 2)

    while offset < len(stream):
        pc = take(width)
        private = []
        empty = False
        while True:
            op, bit, jump = code[pc]
            r = None
            if op == "putA":
                if len(high) == border:
                    break
                high = (bit,) + high
            elif op == "getA":
                r, high = (high[0] if high else None), high[1:]
            elif op == "putB":
                private.append(bit)
            elif op == "getB":
                if private:
                    r = private.pop()
                elif not empty:
                    r = (0, 1, None)[take(2)]
                    empty = r is None
            elif op == "read":
                r = (0, 1, None)[take(2)]
            pc = jump[r]
    return high


class Orbit(unittest.TestCase):
    def test_trajectory(self):
        # 对所有允许的冗余代表寻找便宜消息，不能先挑一条固定轨道路径。
        for p in (127, 1031, 8191):
            roots = list(range(1, p//2 + 1))
            m = 16
            for a in range(7):
                values = [pow(v, 2**a, p) for v in roots]
                self.assertEqual(len(set(values)), len(roots))
                for g in (1, 2, 3):
                    e = 2**g
                    boxes = defaultdict(set)
                    for v, z in zip(roots, values):
                        x = z * 2**(a+19) % p
                        y = pow(z, e, p) * 2**(a+g+19) % p
                        for u in (x, x+p):
                            for w in (y, y+p):
                                boxes[u//m, w//m].add(v)
                    # 按每个输入高位块的两个最大桶选解码表。
                    rows = defaultdict(list)
                    for (u, _), vs in boxes.items():
                        rows[u].append(vs)
                    lucky = set()
                    for row in rows.values():
                        for vs in sorted(row, key=len, reverse=True)[:2]:
                            lucky.update(vs)
                    self.assertLessEqual(len(lucky), 2*((2*p+m-1)//m)+(e-1)*(2*m)**2)

    def test_failures(self):
        self.assertEqual({pow(i, 2**4, 17) for i in range(1, 9)}, {1})
        qr = {i*i % 127 for i in range(1, 127)}
        self.assertTrue(all(pow(x, 2**6, 127) == x for x in qr))
        # 在奇阶子群中对指数做逆变换，能使整段编码不变，末端解码仍未解决。
        for j in range(13):
            inv = pow(2**j, -1, 63)
            self.assertTrue(all(pow(pow(x, 2**j, 127), inv, 127) == x for x in qr))

    def test_replay(self):
        rng = random.Random(2507)
        bits = lambda n: tuple(rng.randrange(2) for _ in range(n))
        for _ in range(160):
            a, b, tape = bits(24), bits(rng.randrange(20)), bits(rng.randrange(30))
            code = []
            for i in range(300):
                op = rng.choice(["getA", "putA", "getA", "putB", "getB", "read"])
                code.append((op, rng.randrange(2),
                             {r: min(300, i+rng.randint(1, 3)) for r in (0, 1, None)}))
            final = run(code, a, b, tape)[-1][1]
            for _ in range(abs(len(a)-len(final))):
                code.append(("putA" if len(final) < len(a) else "getA", rng.randrange(2),
                             dict.fromkeys((0, 1, None), len(code)+1)))
            states = run(code, a, b, tape)
            self.assertEqual(len(states[-1][1]), len(a))
            heights = [len(u)+len(v) for _, u, v, _ in states]
            drop = max(max(heights[:i+1])-h for i, h in enumerate(heights))
            total = 0
            for i in range(1, len(a)):
                msg, entries, old = message(code, states, len(a)-i)
                self.assertEqual(replay(code, a[i:], msg), states[-1][1][i:])
                self.assertLessEqual(old, drop*entries)
                total += entries
            self.assertLessEqual(total, len(states)-1)

    def test_preloaded_stack(self):
        # 预供倒序答案时一次弹空和一次回填就够了，忽略旧副栈位会得到假下界。
        a = (0,)*128
        outputs = set()
        code = [("getA", 0, dict.fromkeys((0, 1, None), i+1)) for i in range(len(a))]
        for _ in a:
            i = len(code)
            code.extend([("getB", 0, {0: i+1, 1: i+2}),
                         ("putA", 0, {None: i+3}), ("putA", 1, {None: i+3})])
        for bit in (0, 1):
            states = run(code, a, (bit,)*128, ())
            msg, entries, old = message(code, states, 64)
            self.assertEqual(entries, 1)
            self.assertEqual(old, 65)
            self.assertEqual(len(states)-1, 3*128)
            outputs.add(replay(code, a[64:], msg))
        self.assertEqual(len(outputs), 2)


if __name__ == "__main__":
    unittest.main()
