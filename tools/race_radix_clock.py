"""逐位双栈排程。各寄存器的同一位组成一列，每次重排另付完整往返。"""
from collections import Counter
from race_radix import N, gate, project, down, check, radix

B = 211


class Stack:
    def __init__(self, bits=2, parallel=False, fixed=0, cert=None):
        self.bits, self.parallel, self.fixed = bits, parallel, fixed
        self.rails = {"n": N}
        self.peak = self.width()
        self.rounds = self.squares = self.muls = self.linear = self.reduce = 0
        self.bill = Counter()
        self.adds = 0
        # 单轨读入、压入并反转。弹旧列时同步扩轨。
        self.bill["输入"] = B+1
        self.bill["搬运"] = 3*B
        if cert is not None:
            check(0 <= cert < N)
            self.rails["z"] = cert
            self.bill["输入"] += B+1
        self.peak = self.width()
        self.bill["搬运"] += B*(1+3*self.width())
        self.rounds += 1

    def width(self):
        return max(self.fixed, len(self.rails))

    def repack(self, keep, new=()):
        keep = ("n",)+tuple(keep)
        check(len(set(keep+tuple(new))) == len(keep)+len(new))
        w = self.width()
        self.rails = {**{x: self.rails[x] for x in keep}, **dict.fromkeys(new, 0)}
        v = self.width()
        self.peak = max(self.peak, v)
        # 即使位宽不变也保守收取一次重排，新增列写零。
        self.bill["搬运"] += B*(w+3*v)
        self.rounds += 1

    def affine(self, dst, terms, c=0):
        self.linear += 1
        self.adds += sum(abs(k) for _, k in terms)+int(c != 0)
        if dst not in self.rails:
            self.repack(list(self.rails)[1:], [dst])
        self.plane([(dst, terms, c)], "线性")

    def plane(self, jobs, tag):
        # 各目标的有符号进位向量并行。不从未访问的位取得商或后续数位。
        w = self.width()
        nexts = {}
        for dst, terms, c in jobs:
            lo = sum(min(k, 0) for _, k in terms)-int(c < 0)
            hi = sum(max(k, 0) for _, k in terms)+int(c > 0)
            carry = [c]*(hi-lo+1)
            data = [(self.rails[j], k) for j, k in terms]
            raw = 0
            for i in range(B):
                d = sum(((v >> i) & 1)*k for v, k in data)
                raw |= ((d+carry[-lo]) & 1) << i
                nb = (N >> i) & 1
                for j in range(lo, hi+1):
                    carry[j-lo] = (carry[j-lo]+d-j*nb)//2
            q = max(j for j in range(lo, hi+1) if carry[j-lo] >= 0)
            r, result = 0, 0
            for i in range(B):
                r += ((raw >> i) & 1)-q*((N >> i) & 1)
                result |= (r & 1) << i
                r //= 2
            # 主机大整数核对不提供机器输入。
            check(result == (c+sum(v*k for v, k in data)) % N)
            nexts[dst] = result
            self.reduce += 1
        self.rails.update(nexts)
        self.bill[tag] += 8*B*w
        self.rounds += 2

    def batch(self, jobs):
        if not self.parallel and len(jobs) > 1:
            for op in jobs:
                self.batch([op])
            return
        self.repack(list(self.rails)[1:], [op[0] for op in jobs])
        self.muls += len(jobs)
        self.squares += sum(a == b for _, a, b in jobs)
        self.bill["预读"] += 4*B*self.width()
        self.rounds += 1
        # 回程预取下一组乘数位。位号由固定窗口的控制位置指定。
        for i in reversed(range(0, B, self.bits)):
            task = []
            for dst, a, b in jobs:
                digit = (self.rails[b] >> i) & ((1 << self.bits)-1)
                terms = [(a, digit)]
                if i+self.bits < B:
                    terms.append((dst, 1 << self.bits))
                task.append((dst, terms, 0))
            self.plane(task, "乘与约化")

    def mul(self, dst, a, b):
        self.batch([(dst, a, b)])

    def div(self, src, d):
        # 先在高位起的回程求余。因数八仅需 n 的低三位，因数三需 n 模三。
        self.bill["整除"] += 8*B*self.width()
        self.rounds += 2
        z = self.rails[src]
        a, b = 0, 0
        for i in reversed(range(B)):
            a = (a*2+((z >> i) & 1)) % d
            b = (b*2+((N >> i) & 1)) % d
        j = next(k for k in range(d) if (a+k*b) % d == 0)
        carry, raw = 0, 0
        for i in range(B):
            carry += ((z >> i) & 1)+j*((N >> i) & 1)
            raw |= (carry & 1) << i
            carry //= 2
        out = 0
        for i in reversed(range(B)):
            bit, carry = divmod(2*carry+((raw >> i) & 1), d)
            out = 2*out+bit
        check(not carry and 0 <= out < N and out*d == z+j*N)
        self.rails[src] = out

    def report(self, label, output):
        tail = B*self.width()+1+B*int(output)
        moves = sum(self.bill.values())-self.bill["输入"]+B*self.width()
        print(label, "积/平方/线性/约化/峰宽/往返/栈操作/含尾时钟",
              self.muls, self.squares, self.linear, self.reduce, self.peak,
              self.rounds, moves, sum(self.bill.values())+tail, dict(self.bill), flush=True)

    def rename(self, **dest):
        # 仅更换控制中轨道的名字。
        self.rails = {dest.get(k, k): v for k, v in self.rails.items()}


def baseline(pair, prefix=1, k=24, bits=2):
    t = Stack(parallel=pair, bits=bits)
    word = bin((N+1)//(4*7**k))[2:]
    if prefix == 1:
        t.affine("x", [], -5)
        t.affine("y", [], 23)
    else:
        t.affine("x", [], 2)
        t.affine("y", [], -5)
        r = int(word[:prefix], 2)
        if recurrence(t, "x", "y", r) == "x":
            t.rename(x="y", y="x")
    for bit in word[prefix:]:
        j = "y" if bit == "1" else "x"
        t.batch([("c", "x", "y"), ("d", j, j)])
        t.affine("c", [("c", 1)], 5)
        t.affine("d", [("d", 1)], -2)
        t.repack(["c", "d"])
        t.rename(d=j, c="x" if bit == "1" else "y")
    t.affine("x", [("x", -1), ("y", -1)])
    t.div("x", 3)
    check(t.rails["x"] == project(N, (N+1)//(2*7**k)))
    t.report(("二进制并排" if pair else "二进制串行")+f"{k}_{prefix}_{bits}", True)


def iterate(t, held, depth):
    t.mul("s", "x", "x")
    if depth:
        t.batch([("a", "x", "s"), ("b", "y", "s"), ("c", "s", "s")])
        t.affine("d", [("c", 1), ("s", -5)], 6)
        t.affine("c", [("c", 1), ("s", -7)], 14)
        t.repack(held+["x", "y", "a", "b", "c", "d"])
        t.batch([("u", "a", "c"), ("v", "b", "d")])
        t.affine("u", [("u", 1), ("x", -7)])
        t.affine("v", [("v", 1), ("y", -1)])
    else:
        t.mul("b", "s", "s")
        t.mul("c", "s", "b")
        # 先将 c 改写为第二个因子，再用差式原位改写 b。
        t.affine("c", [("c", 1), ("b", -5), ("s", 6)], -1)
        t.affine("b", [("c", 1), ("b", -2), ("s", 8)], -6)
        t.repack(held+["x", "y", "b", "c"])
        if t.parallel:
            t.batch([("u", "x", "b"), ("v", "y", "c")])
        else:
            t.mul("u", "x", "b")
            t.repack(held+["u", "y", "c"])
            t.mul("v", "y", "c")
    t.repack(held+["u", "v"])
    t.rename(u="x", v="y")


def begin(t):
    t.affine("x", [], -5)
    t.affine("y", [], 1)
    held = []
    for k in (2, 3, 3, 3, 2):
        t.mul("s", "x", "x")
        if k == 2:
            t.mul("v", "x", "y")
            t.affine("s", [("s", 1)], -2)
            t.repack(held+["s", "v"])
            t.rename(s="x", v="y")
        else:
            t.affine("s", [("s", 1)], -3)
            t.mul("u", "x", "s")
            t.affine("s", [("s", 1)], 2)
            t.mul("v", "y", "s")
            t.repack(held+["u", "v"])
            t.rename(u="x", v="y")
            if not held:
                t.affine("p", [("x", 1)])
                t.affine("q", [("y", 1)])
                held = ["p", "q"]
    t.affine("a", [("x", 1), ("y", 1)])
    t.affine("b", [("p", 1), ("q", 1)])
    t.mul("r", "a", "b")
    t.repack(["x", "y", "p", "q", "r"])
    t.mul("a", "p", "x")
    t.mul("b", "q", "y")
    t.affine("p", [("a", 1), ("b", 21)])
    t.affine("q", [("r", 1), ("a", -1), ("b", -1)])
    t.affine("a", [("p", 1), ("q", -7)])
    t.affine("b", [("q", 21), ("p", -7)])
    t.repack(["x", "y", "a", "b"])
    t.rename(a="p", b="q")


def recurrence(t, x, y, count):
    for _ in range(count):
        t.affine(x, [(y, -5), (x, -1)])
        x, y = y, x
    return y


def run(mode):
    t = Stack(parallel=mode != "串行")
    if mode == "原式":
        begin(t)
        held = ["p", "q"]
    else:
        # 初值由小常数和 107 次递推生成，不存储 108 或 114 的大常量。
        t.affine("x", [], 2)
        t.affine("y", [], -5)
        t.affine("a", [], 0)
        t.affine("b", [], 1)
        check(recurrence(t, "x", "y", 107) == "x")
        check(recurrence(t, "a", "b", 107) == "a")
        t.repack(["x", "a"])
        t.rename(a="y")
        held = []
    for _ in range(48):
        iterate(t, held, mode == "三层")
    if held:
        t.batch([("s", "x", "p"), ("b", "y", "q")])
        t.affine("s", [("s", 1), ("b", 1)])
        t.div("s", 8)
        t.repack(["s"])
        t.rename(s="z")
    else:
        t.affine("c", [("x", 1), ("y", -7)])
        t.affine("d", [("x", -6), ("y", 28)])
        t.repack(["c", "d"])
        v = recurrence(t, "c", "d", 113)
        t.div(v, 2)
        t.repack([v])
        t.rename(**{v: "z"})
    check(t.rails["z"] == radix(N))
    t.report(mode+"24", True)
    for k in range(23, 17, -1):
        z = t.rails["z"]
        t.mul("a", "z", "z")
        t.affine("a", [("a", 3)], 2)
        t.mul("b", "a", "a")
        t.affine("b", [("b", 1)], -2)
        t.affine("a", [("a", 1)], 1)
        t.mul("c", "a", "b")
        t.affine("c", [("c", -1)], -1)
        t.repack(["z", "c"])
        t.mul("d", "z", "c")
        t.repack(["d"])
        t.rename(d="z")
        check(t.rails["z"] == down(z, N) == project(N, (N+1)//(2*7**k)))
        if k == 20:
            t.report(mode+"20", True)


def verify(k, forged=False, bits=2):
    z = 0 if forged else project(N, (N+1)//(2*7**k))
    t = Stack(bits=bits, parallel=True, cert=z)
    t.mul("a", "z", "z")
    t.affine("a", [("a", -3)], -2)
    t.repack(["a"])
    for _ in range(k-1):
        t.mul("s", "a", "a")
        t.batch([("u", "a", "s"), ("v", "s", "s")])
        t.affine("v", [("v", 1), ("s", -7)], 14)
        t.repack(["a", "u", "v"])
        t.mul("w", "u", "v")
        t.affine("w", [("w", 1), ("a", -7)])
        t.repack(["w"])
        t.rename(w="a")
    t.mul("b", "a", "a")
    t.affine("b", [("b", 1)], -2)
    t.affine("a", [("a", 1)], 1)
    t.mul("c", "a", "b")
    t.affine("c", [("c", 1)], 1)
    check((t.rails["c"] == 0) == gate(N, k, z) == (not forged))
    t.report(("伪" if forged else "验")+str(k)+"_"+str(bits), False)


def malformed(bits):
    # 从已知位长的输入开始，尾部检查与最后一列装载衔接。
    steps = 4*B+1
    borrow = 0
    for i in range(B):
        steps += 1
        if i == len(bits):
            return steps+1
        borrow = (bits[i]-((N >> i) & 1)+borrow)//2
        steps += 3
    steps += 1
    check(len(bits) > B or borrow == 0)
    return steps+1



if __name__ == "__main__":
    for arg in __import__("sys").argv[1:]:
        if arg == "宽":
            for k in (20, 24):
                verify(k, False, 3)
        elif arg == "混合":
            print("空、短一位、长尾、越界的入口停机", *(malformed([0]*i) for i in [0, B-1, B+1]), malformed([1]*B))
            verify(20, True)
            for k in [24, 20]:
                for bits in [2, 3]:
                    baseline(True, 8, k, bits)
        elif arg.startswith("验"):
            verify(int(arg[1:]))
        elif arg.startswith("二"):
            baseline(arg == "二并")
        else:
            run(arg)
