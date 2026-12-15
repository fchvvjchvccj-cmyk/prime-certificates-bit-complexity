"""六进制双栈的射影链、单字段制证及整数递推。依赖上一轮的逐位乘加和装帧。"""
from lucas_blend_stack import Machine, Stop, bits


class Ray(Machine):
    def __init__(self, lanes=2):
        super().__init__(lanes, True)
        self.inv_steps = 0
        self.raw_input = False
        self.failure = ""

    def reject(self, why):
        self.failure = why
        self.finish(False)

    def canonical(self, u, half=False):
        # 父类读入字段后默认转为半迹。射影输入只须保留规范原字。
        if not self.raw_input:
            super().canonical(u, half)

    def line(self, phase, *jobs):
        # 同步取原行的各线性组合。第一趟取欧氏低列，第二趟折入两个顶字。
        self.phase = phase
        carry = [[terms[-1], 0] for _, terms in jobs]

        def add(row, first):
            prev = row[:]
            for i, (u, t) in enumerate(jobs):
                for j in (0, 1):
                    x = sum(k*prev[v+j] for k, v in t[:-1])
                    carry[i][j], row[u+j] = divmod(x+carry[i][j], 6)
        self.sweep(add)
        for i, (u, t) in enumerate(jobs):
            x, y = [sum(k*self.top[v+j] for k, v in t[:-1])+carry[i][j] for j in (0, 1)]
            assert max(abs(x), abs(y)) <= 128
            carry[i] = [y, x-y]

        def fold(row, first):
            for i, (u, _) in enumerate(jobs):
                for j in (0, 1):
                    carry[i][j], row[u+j] = divmod(row[u+j]+carry[i][j], 6)
        self.sweep(fold)
        for i, (u, _) in enumerate(jobs):
            self.top[u:u+2] = carry[i]

    def invert(self, u):
        # x,y 存于 4,6，模 n 的贝祖系数在 8,10。最高列比较独立于低列。
        self.phase = "逆元"
        self.canonical(u)

        def init(row, first):
            row[4:12] = row[u:u+2]+[5, 0, int(first), 0, 0, 0]
        self.sweep(init)
        self.top[4:12] = self.top[u:u+2]+[0, 1, 0, 0, 0, 0]
        while True:
            cmp = [0, 0]
            zero = [True, True]
            one = [True, True]
            even = [False, False]

            def inspect(row, first):
                for i, v in enumerate((4, 6)):
                    if first:
                        even[i] = not row[v] % 2
                    zero[i] &= not (row[v] or row[v+1])
                    one[i] &= row[v] == int(first) and row[v+1] == 0
                for j in (0, 1):
                    if row[4+j] != row[6+j]:
                        cmp[j] = 1 if row[4+j] > row[6+j] else -1
            self.sweep(inspect)
            for i, v in enumerate((4, 6)):
                if self.top[v+1]:
                    one[i] = zero[i] = False
            for i in (0, 1):
                if one[i]:
                    self.copy([(8, 8+2*i)])
                    return
            if any(zero):
                self.reject("非单位")
            diff = self.top[5]-self.top[7] or cmp[1] or cmp[0]
            if not diff:
                self.reject("非单位")
            take = (0 if even[0] else 1) if any(even) else int(diff < 0)
            a, b = 4+take*2, 6-take*2
            if not even[take]:
                self.line("逆元", (a, [(1, a), (-1, b), 0]),
                          (a+4, [(1, a+4), (-1, b+4), 0]))
            self.canonical(a, half=True)
            self.canonical(a+4, half=True)
            self.inv_steps += 1

    def sixth(self):
        # (X,Y) 对应 s=X+Y，c=Y。先立方再平方，不除以随输入变化的数。
        s = [(1, 0), (1, 2), 0]
        c = [(1, 2), 0]
        self.gate([(4, s, None, 1, 0), (6, c, None, 1, 0)])
        self.gate([(8, s, [(1, 4), (-9, 6), 0], 1, 0),
                   (10, c, [(1, 4), (-1, 6), 0], 3, 0)])
        self.gate([(0, [(1, 8), (1, 10), 0], [(1, 8), (-3, 10), 0], 1, 0),
                   (2, [(1, 8), 0], [(1, 10), 0], 2, 0)])

    def companion(self, u, v, x, y, dest, square):
        # 在 X²+5X+13 的商环上原样求幂。保留精确的常数项和一次项。
        def term(i):
            return [(1, i), 0]
        self.gate([(8, term(u), None if square else term(x), 1, 0),
                   (10, term(v), None if square else term(y), 1, 0)])
        self.gate([(12, [(1, u), (1, v), 0], None if square else [(1, x), (1, y), 0], 1, 0)])
        self.line("伴随合并", (dest, [(1, 8), (-13, 10), 0]),
                  (dest+2, [(1, 12), (-1, 8), (-6, 10), 0]))

    def scalar_six(self):
        self.companion(0, 2, 0, 2, 4, True)
        self.companion(4, 6, 0, 2, 0, False)
        self.companion(0, 2, 0, 2, 0, True)

    def run_count(self, kind, step):
        # 所有循环标都在最后一列，运行 m、m-1、j、j-1 次，m=2j。
        parity = 0

        def init(row, first):
            nonlocal parity
            row[-1] = int((not kind.startswith("j") or not parity)
                          and not (kind.endswith("-") and first))
            parity ^= 1
        self.phase = "阶段标记"
        self.sweep(init)
        while True:
            found = False

            def tick(row, first):
                nonlocal found
                if row[-1] and not found:
                    row[-1] = 0
                    found = True
            self.phase = "阶段标记"
            self.sweep(tick)
            if not found:
                return
            step()

    def load_projective(self, tape):
        self.phase = "输入"
        self.raw_input = True
        self.field(0, tape)
        self.raw_input = False
        if self.get(tape) is not None:
            self.reject("尾长")
        self.line("射影装入", (0, [(2, 0), -2]), (2, [1]))

    def projective(self, size, single, gen, tape):
        if single and not gen:
            self.load_projective(tape)
        else:
            c = 3 if size == 10 else -3
            self.line("固定起点", (0, [-5-c]), (2, [c]))
            self.run_count("m", self.sixth)
            # 乘 -5+c√(-3)，其中 c 为起点的第二坐标。缩放因子始终是二的幂。
            self.line("乘起点", (0, [(-5-c, 0), (-4*c, 2), 0]),
                      (2, [(c, 0), (c-5, 2), 0]))
            if single:
                self.run_count("j", self.sixth)
                self.invert(2)
                self.gate([(14, [(1, 0), (2, 2), 0], [(1, 8), 0], 1, 0)])
                self.phase = "正规化"
                self.canonical(14, half=True)
                self.line("自验装入", (0, [(2, 14), -2]), (2, [1]))
        self.run_count("j-" if single else "m-", self.sixth)
        if not self.zero([(1, 0), (4, 2)], 0):
            self.reject("终检")
        if single and gen:
            self.phase = "输出"
            self.field(14)

    def scalar(self, size):
        self.line("伴随起点", (0, [0]), (2, [1]))
        self.run_count("m", self.scalar_six)
        self.line("乘起点", (0, [(-13, 2), 0]), (2, [(1, 0), (-5, 2), 0]))
        self.run_count("m-", self.scalar_six)
        self.line("递推末值", (0, [(1, 0), (2 if size == 10 else -7, 2), 0]))
        if not self.zero([(1, 0)], 0):
            self.reject("终检")

    def execute(self, mode, digits, proof=None):
        assert mode in ("single", "bit", "scalar")
        gen = proof is None
        tape = None if gen else iter(proof)
        try:
            size = self.mount(iter(digits))
            if not gen and mode != "single":
                if self.get(tape) != 1 or self.get(tape) is not None:
                    self.reject("单位位")
            if mode == "scalar":
                self.scalar(size)
            else:
                self.projective(size, mode == "single", gen, tape)
            if gen and mode != "single":
                self.out.append(1)
                self.write += 1
            self.finish(True)
        except Stop as result:
            assert self.halt == 1 and self.push-self.pop == len(self.a)+len(self.b)
            assert not self.out or result.args[0]
            return bool(result.args[0])


def count(machine):
    return machine.push+machine.pop+machine.read+machine.write+machine.halt
