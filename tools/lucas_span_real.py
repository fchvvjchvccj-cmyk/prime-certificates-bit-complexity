"""三幂分圆环的规范 Jacobi 和。实子环递推与独立全环幂逐系数比较。"""
from math import gcd, isqrt
from sys import argv


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def jacobi(p, m):
    c = 3*m
    assert prime(p) and p % c == 1
    d = (p-1)//c
    a = next(a for a in range(2, p) if pow(a, (p-1)//3, p) != 1)
    w = pow(a, d, p)
    index = {pow(w, i, p): i for i in range(c)}
    assert len(index) == c
    v = [0]*c
    for t in range(2, p):
        v[index[pow(t*(1-t) % p, d, p)]] += 1
    return v


def cyc(a, b):
    c = len(a)
    v = [0]*c
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[(i+j) % c] += x*y
    return v


class Ring:
    def __init__(self, m, n):
        assert n > 3 and gcd(6, n) == 1
        self.m, self.n = m, n
        self.zero = [0]*m
        self.one = [1]+[0]*(m-1)

    def plus(self, *terms):
        return [sum(a*v[i] for a, v in terms) % self.n for i in range(len(terms[0][1]))]

    def fold(self, v):
        m = self.m
        return [(v[i]-v[2*m+i % m]) % self.n for i in range(2*m)]

    def full(self, x, y):
        z = [0]*self.m
        return self.fold(cyc(x+z, y+z))

    def autom(self, v, t):
        c = len(v)
        w = [0]*c
        assert gcd(c, t) == 1
        for i, a in enumerate(v):
            w[t*i % c] = a
        return self.fold(w)

    def power(self, x, k):
        y = [1]+[0]*(len(x)-1)
        while k:
            if k % 2:
                y = self.full(x, y)
            x = self.full(x, x)
            k //= 2
        return y

    def term(self, z, i, a):
        # t_i 为一对反向幂，首基向量是 1。
        m = self.m
        i %= 3*m
        i = min(i, 3*m-i)
        if i == 0:
            z[0] += 2*a
        elif i < m:
            z[i] += a
        elif i == m:
            z[0] -= a
        else:
            z[i-m] -= a
            z[2*m-i] -= a

    def trace(self, v):
        z = self.zero[:]
        for i, a in enumerate(v):
            self.term(z, i, a)
        return [t % self.n for t in z]

    def lift(self, x):
        v = [0]*(3*self.m)
        v[0] = x[0]
        for i, a in enumerate(x[1:], 1):
            v[i] += a
            v[-i] += a
        return self.fold(v)

    def mul(self, x, y):
        z = [a*y[0] for a in x]
        for j in range(1, self.m):
            z[j] += x[0]*y[j]
            for i in range(1, self.m):
                self.term(z, i+j, x[i]*y[j])
                self.term(z, i-j, x[i]*y[j])
        return [t % self.n for t in z]

    def ladder(self, x, l, k):
        # 从指数一开始，零位完全跳过固定向量 x 的卷积。
        assert k > 0
        v, a, u = x, self.one, l % self.n
        for bit in bin(k)[3:]:
            a, v = self.mul(a, v), self.plus((1, self.mul(v, v)), (-2*u, self.one))
            u = u*u % self.n
            if bit == "1":
                c = self.plus(((self.n+1)//2, self.plus((1, v), (1, self.mul(x, a)))))
                v, a = self.plus((1, self.mul(x, c)), (-2*l, a)), c
                u = u*l % self.n
        return v, a

    def probe(self, p, raw):
        n = self.n
        assert n % p
        j, b, s = [self.autom(raw, t) for t in (1, -1, n)]
        assert self.full(j, b) == [p % n]+[0]*(2*self.m-1)
        x = self.trace(raw)
        assert self.lift(x) == self.plus((1, j), (1, b))
        v, a = self.ladder(x, p, n)
        jac = self.plus((1, self.lift(v)), (1, self.full(self.plus((1, j), (-1, b)), self.lift(a))))
        ref = self.power(j, n)
        assert jac == self.plus((2, ref))
        inv = pow(p, -1, n)
        t = self.plus((inv, self.trace(cyc(raw, raw))))
        u = self.plus((inv, self.full(j, j)))
        assert self.lift(t) == self.plus((1, u), (inv, self.full(b, b)))
        h = (n-1)//2
        d, f = self.ladder(t, 1, h)
        g = self.plus(((n+1)//2, self.plus((1, d), (1, self.mul(t, f)))))
        c = self.plus((1, self.full(self.lift(g), j)), (-1, self.full(self.lift(f), b)))
        assert c == self.full(j, self.power(u, h))
        e = pow(p, h, n)
        assert ref == self.plus((e, c))
        signed = c == s or c == self.plus((-1, s))
        if signed:
            assert self.power(u, n) == self.plus((inv, self.full(s, s)))
        if prime(n):
            assert ref == s and signed and c == self.plus((e, s))
        return signed, ref == s, (j, s, c, ref, e)


def tests():
    count = primes = powers = 0
    for m in (1, 3, 9, 27):
        ps = [p for p in range(3*m+1, 1200, 3*m) if prime(p)][:3]
        for p in ps:
            v = jacobi(p, m)
            for n in [5, 7, 11, 13, 17, 19, 23, 25, 35, 49, 55, 65, 77, 91, 121, 125,
                      143, 169, 187, 221, 289, 343, 385, 1105, 1729, 6601, 2**31-1]:
                if n % p and gcd(n, 6) == 1:
                    Ring(m, n).probe(p, v)
                    count += 1
                    primes += prime(n)
                    powers += isqrt(n)**2 == n or n in (125, 343)
        print("维数", m, ps, flush=True)
    print("逐系数对照、素数、含重因子幂", count, primes, powers)


def search():
    # C=3 时可先用两坐标筛，再用不依赖该筛的通用程序核对。
    for p in range(7, 3000, 3):
        if not prime(p):
            continue
        raw = jacobi(p, 1)
        for n in range(5, 20000, 2):
            if not n % 3 or not n % p or prime(n):
                continue
            r = Ring(1, n)
            j = r.fold(raw)
            s = r.autom(raw, n)
            u, v = j
            t = (2*u-v) % n
            a, b = 1, 0
            for bit in bin(n)[2:]:
                a, b = (a*a-b*b) % n, (2*a*b-b*b) % n
                if bit == "1":
                    a, b = (a*u-b*v) % n, (a*v+b*u-b*v) % n
            e = pow(p, (n-1)//2, n)
            if [a, b] == s:
                continue
            if [a, b] in [[(z*c) % n for c in s] for z in (e, -e)]:
                signed, full, row = r.probe(p, raw)
                assert signed and not full
                print("反例 n、辅助素数、原始和、迹、读数", n, p, raw, t, row, flush=True)
                return
    print("未命中")


if __name__ == "__main__":
    {"tests": tests, "search": search}[argv[1]]()
