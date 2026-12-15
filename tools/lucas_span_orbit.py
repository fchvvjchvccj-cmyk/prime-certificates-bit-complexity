"""固定起点 36 的 b 次迭代。核对第 j 和 2j 次状态，若不同就走完余下的所有层。"""
from lucas_span_narrow import Timing, Readout
from lucas_span_stack import bits, Stop
from lucas_ray_math import dickson
from lucas_ray_check import data


class Endpoint:
    def layer(self, u):
        for _ in range(2):
            u = self.update(u, True, True)
        return u

    def residue(self):
        # 行标记用两种颜色交替。每次除二消掉一个输入位，同时把余数加一。
        self.sweep(lambda row, _: row.__setitem__(-1, 0))
        color = 0
        more = True
        while more:
            more = self.bit_div(4, False)
            found = False
            full = True

            def tick(row, first):
                nonlocal found, full
                if row[-1] == color:
                    if found:
                        full = False
                    else:
                        found = True
                        row[-1] ^= 1
            self.sweep(tick)
            assert found
            if full:
                color ^= 1
        while True:
            found = False

            def consume(row, first):
                nonlocal found
                if not found and row[-1] != color:
                    row[-1] = color
                    found = True
            self.sweep(consume)
            if not found:
                return
            yield None

    def execute(self, digits, jump):
        self.mode = "center"
        self.repeated = False
        try:
            flag = self.mount_span(digits)
            self.phase = "原始起点"
            self.line((0, [], -1))
            self.const_div(0, 13, 19 if flag == 10 else 11)
            self.modulus(4)
            u = 0
            more = True
            if jump:
                self.phase = "真实前缀"
                for stage in range(2):
                    for _ in self.indices():
                        assert more
                        more = self.bit_div(4, False)
                        u = self.layer(u)
                    if stage == 0:
                        self.line((1, [(1, u)], 0))
                self.phase = "核对返回"
                assert u == 0
                self.line((2, [(1, u), (-1, 1)], 0))
                self.canonical(2)
                self.repeated = not any(self.vec(self.top, 2))

                def compare(row, first):
                    self.repeated &= not any(self.vec(row, 2))
                self.sweep(compare)
            self.phase = "余下迭代"
            if self.repeated:
                for _ in self.residue():
                    u = self.layer(u)
            else:
                while more:
                    more = self.bit_div(4, False)
                    u = self.layer(u)
            self.phase = "保存"
            self.line((5, [(1, u)], 0))
            self.canonical(5)
            self.phase = "输出"
            self.field_io(5)
            self.finish(True)
        except Stop as end:
            assert self.halt == 1
            return end.args[0]


class Timed(Endpoint, Timing):
    pass


class Compared(Endpoint, Readout):
    pass


def run():
    for j in (2, 5, 8, 14, 20):
        n, _, ok, _ = data(j)
        t = -pow(13, -1, n) % n
        b = n.bit_length()
        oracle = bits(dickson(t, 36**b, n), b)
        for jump in (False, True):
            op = Timed(4, j > 8, 4)
            assert op.execute(bits(n), jump)
            assert op.out == oracle
            compare = Compared(4, True, 4)
            compare.n, compare.samples = n, 0
            assert compare.execute(bits(n), jump) and compare.out == op.out
            assert compare.report() == op.report()
            if jump and ok:
                assert op.repeated
            print("固定起点", j, b, jump, op.repeated, *op.report(), op.cold, flush=True)


if __name__ == "__main__":
    run()
