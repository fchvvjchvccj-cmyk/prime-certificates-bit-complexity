"""模六定向和变次数轨道证书。外验只收定长二进制种子。"""
from collections import Counter
from math import comb, gcd, isqrt
from secrets import randbits

from flint import fmpz_mod_poly_ctx


class Reject(Exception):
    pass


def require(ok):
    if not ok:
        raise Reject()


class Algebra:
    """每个坐标写成 a+bω。正侧省去第二个多项式的乘法。"""
    def __init__(self, n, seed, cost, full=True):
        require(n > 3 and gcd(n, 6) == 1 and 0 <= seed < n)
        self.n, self.cost = n, cost
        self.neg = n % 6 == 5
        self.N = -n if self.neg else n
        self.C = fmpz_mod_poly_ctx(n)
        self.zero = (self.C([]), self.C([]))
        self.one = self.const(1)
        self.r = (self.C.gen(), self.C([]))
        self.degree = None
        d = self.const(seed)
        if self.neg:
            u = self.add(d, self.const(0, 1))
            d = self.mul(u, self.inv_base(self.conj(u)))
        else:
            require(gcd(n, seed) == 1)
        self.gamma = d
        k = 6 if full else 3
        xi = self.power(self.conj(d) if self.neg else d, abs(self.N-1)//k)
        require(self.add(self.mul(xi, xi), self.one) ==
                (xi if full else self.scale(xi, -1)))
        self.xi = xi

    def const(self, x, y=0):
        return self.C([x]), self.C([y])

    def conj(self, u):
        x, y = u
        return x-y, -y

    def inv_base(self, u):
        a, b = (int(x[0]) for x in u)
        self.cost['inverse'] += 1
        w = (a*a-a*b+b*b) % self.n
        require(gcd(w, self.n) == 1)
        return self.scale(self.conj(u), pow(w, -1, self.n))

    def add(self, u, v):
        return u[0]+v[0], u[1]+v[1]

    def scale(self, u, k):
        return u[0]*k, u[1]*k

    def sub(self, u, v):
        return u[0]-v[0], u[1]-v[1]

    def raw(self, u, v):
        a, b = u
        x, y = v
        if not self.neg:
            return a*x, self.zero[1]
        ax, by = a*x, b*y
        return ax-by, (a+b)*(x+y)-ax-by-by

    def mul(self, u, v):
        d = self.degree
        self.cost[('ring' if d else 'base') + ('_sq' if u is v else '_mul')] += 1
        a, b = self.raw(u, v)
        if d is None or max(a.degree(), b.degree()) < d:
            return a, b
        self.cost['fold'] += 1
        high = self.raw((a.right_shift(d), b.right_shift(d)), self.gamma)
        return self.add((a.truncate(d), b.truncate(d)), high)

    def power(self, u, k):
        if k == 0:
            return self.one
        v = u
        for bit in bin(k)[3:]:
            v = self.mul(v, v)
            if bit == '1':
                v = self.mul(v, u)
        return v


def parameters(n):
    # 轨道长度 D。用精确整数比较选择平移数，避免浮点舍入。
    b = n.bit_length()
    d = 3
    h = 1 if n % 6 == 1 else 2
    while True:
        D = h*d
        target = n**isqrt(D)
        if comb(2*D-1, D) > target:
            break
        d *= 3
    lo, hi = 0, D
    while hi-lo > 1:
        k = (lo+hi)//2
        if comb(D-1+k, k) > target:
            hi = k
        else:
            lo = k
    return d, D, hi


def perfect(n, cost):
    for k in range(2, n.bit_length()+1):
        l, h = 1, 1 << ((n.bit_length()+k-1)//k)
        while l+1 < h:
            m = (l+h)//2
            cost['power_cmp'] += 1
            if m**k < n:
                l = m
            else:
                h = m
        if h**k == n:
            return True
    return False


def tower(n, seed, cost):
    R = Algebra(n, seed, cost, False)
    d, D, count = parameters(n)
    cost.update(degree=d, orbit=D, shifts=count)
    require(not perfect(n, cost))
    for a in range(2, count+1):
        cost['trial'] += 1
        require(a < n and n % a != 0)
    R.degree = d
    rn = R.power(R.r, n)
    for a in range(1, count+1):
        c = R.const(a)
        cost['checked'] += 1
        require(R.power(R.add(R.r, c), n) == R.add(rn, c))


def verify(n, cert, gate=tower, cost=None):
    if type(n) is not int or n < 2 or type(cert) is not str or len(cert) != n.bit_length():
        return False
    if any(x not in '01' for x in cert):
        return False
    try:
        gate(n, int(cert, 2), Counter() if cost is None else cost)
        return True
    except Reject:
        return False


def generate(n, word=None, gate=tower, cost=None):
    if not isinstance(n, int) or n < 2:
        return
    b = n.bit_length()
    if word is None:
        word = randbits(b)
    if not 0 <= word < 1 << b:
        return
    cert = format(word, f'0{b}b')
    if verify(n, cert, gate, cost):
        return cert
