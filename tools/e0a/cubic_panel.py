"""固定三十一位的双栈程序轨迹。每个内部时钟都是在耗尽的输入口执行读指令。"""
from collections import Counter
from math import gcd, isqrt
from cubic_rank import F, N0, generate
import cubic_gate as cg

B = 31
# 在固定剩余类上按较小互补因子的六个方向预编译试除表。
TRIALS = tuple(x for x in range(3, isqrt(2**B-1)+1, 2)
               if any(x % F == pow(374, j, F) and x % 9 in (2**j, 9-2**j)
                      for j in range(3)))


def bits(x):
    return [(x >> i) & 1 for i in range(B)]


class Panel:
    def __init__(self, n, width):
        self.n, self.width = n, width
        self.cost, self.ops = Counter(), Counter()
        self.stacks = [[], []]
        self.peak = 0

    def tick(self, key, k=1):
        # 指令 1 读取空输入。不同的固定宽度控制状态负责选择后继。
        self.cost[key] += k
        self.ops[1] += k

    def save(self, u, i):
        for a in u:
            for b in bits(a):
                self.stacks[i].append(b)
                self.ops[3+2*i] += 1
        self.peak = max(self.peak, sum(map(len, self.stacks)))

    def load(self, i):
        row = []
        for _ in range(3):
            x = 0
            for _ in range(B):
                x = x*2+self.stacks[i].pop()
                self.ops[4+2*i] += 1
            row.append(x)
        return tuple(reversed(row))

    def mul(self, x, y):
        v = 0
        for i in reversed(range(B)):
            v = (2*v) % self.n
            v = (v+(x if (y >> i) & 1 else 0)) % self.n
        self.tick('double-add', 2*B)
        return v

    def ring(self, u, v=None):
        a, b, c = u
        if v is None:
            aa, ab, ac, bb, bc, cc = [self.mul(x, y) for x, y in
                                      ((a, a), (a, b), (a, c), (b, b), (b, c), (c, c))]
            self.tick('ring-add', 3)
            d, e, f = 2*ab, 2*ac, 2*bc
        else:
            x, y, z = v
            aa, bb, cc = self.mul(a, x), self.mul(b, y), self.mul(c, z)
            self.tick('ring-add', 3)
            d = self.mul(a, y)+self.mul(b, x)
            e = self.mul(a, z)+self.mul(c, x)
            f = self.mul(b, z)+self.mul(c, y)
        # 乘三用两次加法。所有中间和均可逐次模约化。
        self.tick('ring-add', 9)
        return tuple(t % self.n for t in (aa+f, d+cc+3*f, e+bb+3*cc))

    def make(self):
        # 两个至多三十七位的被除数，固定除数按位长除，形成二十七位指数。
        self.tick('beta', 2*37+5)
        a, b = (35*self.n+27)//F, (27*self.n-8)//F
        assert max(a, b) < 2**27
        u = (1, 0, 0)
        for j in reversed(range(27)):
            if j != 26:
                u = self.ring(u)
            i = ((a >> j) & 1)+2*((b >> j) & 1)
            x, y, z = u
            self.tick('linear', 6)
            u = tuple(t % self.n for t in
                      (u, (z, x+3*z, y), (2*x-y, -y-z, -x-z), (-x-z, -y-x-3*z, -z-y))[i])
            if j and (27-j) % self.width == 0:
                self.save(u, 0)
                u = self.load(0)
        return u

    def check(self, u):
        # 即使有错也用哑值执行固定长度日程。
        x, y = self.n, u[1]
        for _ in range(2*B+1):
            if y:
                x, y = y, x % y
        self.tick('euclid', (2*B+1)*B)
        ok = x == 1
        v8 = self.ring(self.ring(self.ring(u)))
        self.save(v8, 0)
        v9 = self.ring(v8, u)
        self.save(v9, 1)
        v18 = self.ring(v9)
        a, b, c = self.ring(v18, self.load(1))
        self.tick('sigma', 6)
        right = tuple(t % self.n for t in (a+2*b+4*c, c, -b-c))
        left = self.load(0)
        self.tick('equality', 4)
        # 已由整个窗口的素因子间隔引理覆盖，运行时没有逐类试除。
        return ok and left == right

    def run(self, cert=None):
        # 输入限三十一位，超过此长度立即拒绝。窗口内不早退。
        self.ops[1] += B+1
        if self.n.bit_length() != B:
            self.ops[0] += 1
            return False, []
        self.tick('range', 2*B+1)
        ok = self.n % 9 == 2 and self.n % F == 374 and self.n % 2 == 1
        output = []
        if cert is None:
            u = self.make()
        else:
            self.ops[2] += 3*B+1
            row = (cert[:3*B+1]+[0]*(3*B))[:3*B]
            vals = tuple(sum(row[i+j] << j for j in range(B)) for i in range(0, 3*B, B))
            self.tick('decode', 3)
            ok &= len(cert[:3*B+1]) == 3*B and max(vals) < self.n
            u = tuple(x if x < self.n else 0 for x in vals)
        ok &= self.check(u)
        if cert is None and ok:
            output = sum((bits(a) for a in u), [])
            self.ops[7] += len(output)
        assert self.stacks == [[], []]
        self.ops[0] += 1
        return ok, output


def demo():
    cg.n, cg.t = N0, 0
    candidates = [x for x in range(3, 57000, 2)
                  if any(x % F == pow(374, j, F) and x % 9 in (2**j, 9-2**j)
                         for j in range(3))]
    primes = [x for x in candidates if cg.prime_small(x)]
    assert primes == [37967, 47797]
    assert all(p*q % 9 != 2 for p in primes for q in primes)
    assert 37967*57000 > 2**31
    print('offline classes, survivors', len(candidates), primes)
    print('prior trial divisors', TRIALS)
    for width in (1, 4, 27):
        gen = Panel(N0, width)
        ok, c = gen.run()
        assert ok
        assert c == sum((bits(x) for x in generate([F], [[F]])[1][F]), [])
        print('window,steps,peak,ops,arithmetic', width, sum(gen.ops.values()), gen.peak, gen.ops, gen.cost)
    v = Panel(N0, 27)
    assert v.run(c) == (True, [])
    print('verify', sum(v.ops.values()), v.peak, v.ops, v.cost)
    for bad in [[], c[:-1], c+[0], [1]*93, [0]*93, bits(1)+[0]*62, c+[0]*999]:
        z = Panel(N0, 27)
        assert z.run(bad) == (False, []) and z.ops == v.ops
    for n in range(2**30+1, 2**31, 2):
        if n % 9 == 2 and n % F == 374 and n % 5 == 0:
            z = Panel(n, 27)
            assert z.run(c) == (False, []) and z.ops == v.ops
            print('composite test', n, gcd(n, 5))
            break


if __name__ == '__main__':
    demo()
