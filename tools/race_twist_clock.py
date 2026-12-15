"""云端逐列模拟双栈的标量核。每次搬一列展开为相应数量的逐位弹栈与压栈。"""
from collections import Counter
from race_twist_probe import N, H, M, check, project, trace, gate

B = 211


class Tape:
    # 物理列按低位到高位存储。正反两个方向交替，列内位序随方向反转。
    def __init__(self, width, inputs):
        self.width = width
        self.bill = Counter()
        self.rows = []
        self.mul_count = self.squares = self.affine = 0
        # 读 n 与空尾，单轨压栈，倒到另一栈。
        self.bill["装载"] = 4*B+1
        for i in range(B):
            self.rows.append((N >> i) & 1)
        for j, value in enumerate(inputs):
            check(0 <= value < N)
            for i in range(B):
                self.rows[i] |= ((value >> i) & 1) << (j+1)
            # 读证书、弹上一帧、压新帧、完整回程。
            self.bill["装载"] += B*(1+(1 if not j else width)+3*width)
        if inputs:
            self.bill["装载"] += 1
        else:
            # 制证从单轨扩成满帧。
            self.bill["装载"] += B*(1+3*width)

    def inspect(self, j):
        # 仅供模拟器交叉核对，不供机器读取。
        return sum(((c >> j) & 1) << i for i, c in enumerate(self.rows))

    def step(self, dst, terms, const, tag, look=None):
        check(0 < dst < self.width and all(0 < j < self.width for j, _ in terms))
        low = sum(min(k, 0) for _, k in terms) - int(const < 0)
        high = sum(max(k, 0) for _, k in terms) + int(const > 0)
        # 第一趟对所有可能商并行保存有符号进位。仅原值低位写回。
        carries = [const]*(high-low+1)
        mask = ~(1 << dst)
        reverse = []
        for c in self.rows:
            s = sum(k*((c >> j) & 1) for j, k in terms)
            reverse.append((c & mask) | (((s+carries[-low]) & 1) << dst))
            for j in range(low, high+1):
                carries[j-low] = (carries[j-low]+s-j*(c & 1))//2
        q = max(j for j in range(low, high+1) if carries[j-low] >= 0)
        # 恒等回程。第二趟减 q*n，丢弃最高进位，只保留规范余数。
        carry = 0
        for i, c in enumerate(reverse):
            carry += ((c >> dst) & 1)-q*(c & 1)
            self.rows[i] = (c & mask) | ((carry & 1) << dst)
            carry //= 2
        self.bill[tag] += 8*B*self.width
        # 回程时把下一轮的乘数位保留在控制中。
        if look is not None:
            j, i = look
            return (self.rows[i] >> j) & 1

    def add(self, dst, terms, const=0):
        self.affine += 1
        self.step(dst, terms, const, "线性")

    def mul(self, dst, a, b):
        check(dst not in (a, b))
        self.mul_count += 1
        self.squares += a == b
        self.bill["预读"] += 4*B*self.width
        bit = (self.rows[B-1] >> b) & 1
        for i in reversed(range(B)):
            terms = [(a, bit)]
            if i < B-1:
                terms.append((dst, 2))
            bit = self.step(dst, terms, 0, "积与约化", (b, i-1) if i else None)

    def stop(self, out):
        check(self.inspect(out) == 0)
        self.bill["清帧判零与停机"] += B*self.width+1

    def report(self, name):
        print(name, self.width, self.mul_count, self.squares, self.affine,
              dict(self.bill), sum(self.bill.values()), flush=True)


def scalar(k, dual=False):
    m = (N+1)//(2*7**k)
    if dual:
        x = pow(2, (N-1)//3, N)
        t = Tape(5, [trace(5, 2*m, N), x])
        t.mul(3, 2, 2)
        t.add(3, [(3, 1), (2, 1)], 1)
        check(t.inspect(3) == 0)
        t.bill["中途判零"] += 4*B*t.width
        a, b, c, d = 1, 2, 3, 4
    else:
        t = Tape(5, [project(N, m)])
        t.mul(2, 1, 1)
        t.add(2, [(2, -3)], -2)
        a, b, c, d = 2, 1, 3, 4
    for _ in range(k-1):
        t.mul(b, a, a)
        t.add(c, [(b, 1)], -7)
        t.mul(d, b, c)
        t.add(d, [(d, 1)], 14)
        t.mul(c, b, d)
        t.add(c, [(c, 1)], -7)
        t.mul(d, a, c)
        a, d = d, a
    t.mul(b, a, a)
    t.add(b, [(b, 1)], -2)
    t.add(a, [(a, 1)], 1)
    t.mul(c, a, b)
    t.add(c, [(c, 1)], 1)
    t.stop(c)
    t.report("双标量" if dual else f"扭转{k}")


def norm():
    z = pow(2, (N-1)//3, N)*trace(5, (N+1)//H, N) % N
    t = Tape(12, [z])
    # 三对持久槽，五个临时槽，第零轨存模数。输出可覆盖输入。
    def mul(out, a, b):
        t.add(7, [(a, 1), (a+1, 1)])
        if a != b:
            t.add(8, [(b, 1), (b+1, 1)])
        t.mul(9, a, b)
        t.mul(10, a+1, b+1)
        t.mul(11, 7, 7 if a == b else 8)
        t.add(out, [(9, 1), (10, -1)])
        t.add(out+1, [(11, 1), (9, -1), (10, -2)])
    # 初始第二轨清零，第一对的虚部是证书。交换逻辑位置。
    t.add(2, [(1, 1)])
    t.add(1, [])
    for _ in range(23):
        mul(3, 1, 1)
        t.add(5, [(3, 1)], -7)
        t.add(6, [(4, 1)])
        mul(5, 3, 5)
        t.add(5, [(5, 1)], 14)
        mul(5, 3, 5)
        t.add(5, [(5, 1)], -7)
        mul(1, 1, 5)
    mul(3, 1, 1)
    t.add(3, [(3, 1)], -2)
    t.add(1, [(1, 1)], 1)
    mul(5, 1, 3)
    t.add(5, [(5, 1)], 1)
    t.add(1, [(5, 1), (6, -1)])
    t.mul(2, 1, 1)
    t.mul(3, 5, 6)
    t.add(4, [(2, 1), (3, 1)])
    t.stop(4)
    t.report("范数")


def generate(k):
    m = (N+1)//(2*7**k)
    t = Tape(5, [])
    t.add(1, [], -5)
    t.add(2, [], 23)
    a, b, c, d = 1, 2, 3, 4
    for bit in bin(m//2)[3:]:
        t.mul(c, a, b)
        t.add(c, [(c, 1)], 5)
        j = b if bit == "1" else a
        t.mul(d, j, j)
        t.add(d, [(d, 1)], -2)
        a, b, c, d = (c, d, a, b) if bit == "1" else (d, c, a, b)
    t.add(c, [(a, -1), (b, -1)])
    rem = 0
    for col in reversed(t.rows):
        rem = (2*rem+((col >> c) & 1)) % 3
    t.bill["余数"] = 4*B*t.width
    # 加上 0、1 或 2 倍 n。回程从最高进位开始，逐位除三并输出高位在先的列。
    carry = 0
    for i, col in enumerate(t.rows):
        carry += ((col >> c) & 1)+((-rem) % 3)*(col & 1)
        t.rows[i] = (col & ~(1 << c)) | ((carry & 1) << c)
        carry //= 2
    check(0 <= carry < 3)
    for i in reversed(range(B)):
        digit, carry = divmod(2*carry+((t.rows[i] >> c) & 1), 3)
        t.rows[i] = (t.rows[i] & ~(1 << c)) | (digit << c)
    t.bill["整除"] = 4*B*t.width
    check(carry == 0 and t.inspect(c) == project(N, m) and gate(N, k, t.inspect(c)))
    t.bill["低位先输出与停机"] = B*(t.width+1)+1
    t.report(f"投影{k}")


def previous():
    # 对照仅使用已知成功的底数和种子，不把失败归到旧方案。
    t = Tape(6, [])
    t.add(1, [], 2)
    x, y = 1, 2
    for bit in bin((N-1)//3)[3:]:
        t.mul(y, x, x)
        if bit == "1":
            t.add(y, [(y, 2)])
        x, y = y, x
    check(t.inspect(x) == pow(2, (N-1)//3, N))
    t.add(3, [], 5)
    t.add(4, [], 23)
    a, b, c, d = 3, 4, 5, y
    for bit in bin((N+1)//H)[3:]:
        t.mul(c, a, b)
        t.add(c, [(c, 1)], -5)
        j = b if bit == "1" else a
        t.mul(d, j, j)
        t.add(d, [(d, 1)], -2)
        a, b, c, d = (c, d, a, b) if bit == "1" else (d, c, a, b)
    check(t.inspect(a) == trace(5, (N+1)//H, N))
    t.bill["双输出与停机"] = B*(3*t.width+2)+1
    t.report("旧双标量投影")
    del t.bill["双输出与停机"]
    t.mul(c, x, a)
    check(t.inspect(c) == pow(2, (N-1)//3, N)*trace(5, (N+1)//H, N) % N)
    t.bill["单输出与停机"] = B*(t.width+1)+1
    t.report("旧范数投影")


if __name__ == "__main__":
    check(N.bit_length() == B and 3*N == 6*M**3+229*M-3)
    scalar(24)
    scalar(21)
    scalar(24, True)
    norm()
    generate(24)
    generate(21)
    previous()
