"""小因子的 Kummer 矩形与大因子的高斯周期子域。参数一律由验方选择。"""
from collections import Counter
from math import comb, gcd, isqrt
from secrets import randbits
from flint import fmpz_mod_poly_ctx, fmpz_poly
from race_jac import primes, root_up, ceil, perfect, require, Reject, symbol
from race_split import signed_order


def up(b, a, d=100):
    z = b**a
    i, j = 0, 1
    while j**d < z:
        j *= 2
    while i+1 < j:
        h = (i+j)//2
        if h**d < z:
            i = h
        else:
            j = h
    return j


def rectangle(b, k, e, u):
    # 满宽矩形只保证发生碰撞，仍须让乘积计数严格压过根数。
    A = (e-1)//(k*u)
    B = e//(A+1)
    return (e >= 6 and (A+1)*(B+1) > e and k*b*B < e
            and comb(2*e-1, e-1) > 1 << (k*u*A+k*b*B))


def small_parameters(b, u):
    for k in range(1, 1+up(b, 1, 1000)+b.bit_length()**2):
        e = 1
        for l in primes(k+1):
            if k % (l-1) == 0:
                e *= l
                if e >= 4*k*k*u*b:
                    return k, e
    raise Reject()


def kummer(n, k, e, u, coeff, cost):
    b, N = n.bit_length(), n**k
    require(k >= 1 and rectangle(b, k, e, u) and (N-1) % e == 0)
    require(len(coeff) == 2*k and all(0 <= x < n for x in coeff))
    C = fmpz_mod_poly_ctx(n)
    F, a = C(coeff[:k]+[1]), C(coeff[k:])
    one, zero, x = C([1]), C([]), C.gen()
    z = a.pow_mod((N-1)//e, F)
    require(z.pow_mod(e, F) == one)
    rem = e
    for l in primes(isqrt(e)+1):
        if rem % l == 0:
            y = z.pow_mod(e//l, F)
            v = one
            for _ in range(l-1):
                v = (v*y+one) % F
            require(v == zero)
            while rem % l == 0:
                rem //= l
    if rem > 1:
        y = z.pow_mod(e//rem, F)
        v = one
        for _ in range(rem-1):
            v = (v*y+one) % F
        require(v == zero)
    cost['kummer_bits'] += N.bit_length()
    cost['degree'] += e*k
    # 用 k 行 X 多项式表示，先按首一 F 降次，再用 X^e=a 折回。
    if k == 1:
        require((x-one).pow_mod(N, x**e-a) == z*x-one)
        return

    def multiply(A, B):
        row = [zero]*(2*k-1)
        for i, r in enumerate(A):
            for j, s in enumerate(B):
                row[i+j] = row[i+j]+r*s
        for i in reversed(range(k, 2*k-1)):
            for j in range(k):
                row[i-k+j] = row[i-k+j]-row[i]*int(F[j])
        return row[:k]

    def fold(A, B):
        row = multiply(A, B)
        high = multiply([t.right_shift(e) for t in row], [C([int(a[i])]) for i in range(k)])
        return [r.truncate(e)+s for r, s in zip(row, high)]

    init = [x-one]+[zero]*(k-1)
    row = init
    for bit in bin(N)[3:]:
        row = fold(row, row)
        if bit == '1':
            row = fold(row, init)
    require(row == [x*int(z[i])-(1 if i == 0 else 0) for i in range(k)])


def inverse(matrix, n):
    w = len(matrix)
    M = [list(row)+[int(i == j) for j in range(w)] for i, row in enumerate(matrix)]
    for i in range(w):
        j = next((j for j in range(i, w) if gcd(M[j][i], n) == 1), None)
        require(j is not None)
        M[i], M[j] = M[j], M[i]
        inv = pow(M[i][i], -1, n)
        M[i] = [x*inv % n for x in M[i]]
        for j in range(w):
            if j != i:
                a = M[j][i]
                M[j] = [(x-a*y) % n for x, y in zip(M[j], M[i])]
    return [row[w:] for row in M]


class Period:
    def __init__(self, n, r, h, cost):
        require(r % 4 == 3 and r in primes(r) and n % r and h >= 1 and h % 2 == 1 and (r-1) % h == 0)
        self.n, self.r, self.h, self.cost = n, r, h, cost
        w = (r-1)//h
        self.m = w//2
        self.C = C = fmpz_mod_poly_ctx(n)
        self.H = [x for x in range(1, r) if pow(x, h, r) == 1]
        self.rep, self.slot = [], {}
        for i in range(1, r):
            if i not in self.slot:
                for a in self.H:
                    self.slot[i*a % r] = len(self.rep)
                self.rep.append(i)
        require(len(self.rep) == w)
        self.d = signed_order(pow(n, h, r), r)[0]
        hs = set(self.H)
        self.eta = C([int(j in hs) for j in range(r)])
        self.phi = C([1]*r)
        t, cols = C([1]), []
        for _ in range(w):
            cols.append(self.coords(t))
            t = t*self.eta % self.phi
        self.inv = inverse(list(zip(*cols)), n)
        self.mod = C.gen()**w-self.convert(self.coords(t))
        require(self.mod.degree() == w)

    def coords(self, v):
        # 非零指数的单位根为整基，减去常数项即可读取周期系数。
        return [(int(v[i])-int(v[0])) % self.n for i in self.rep]

    def convert(self, vec):
        return self.C([sum(a*b for a, b in zip(row, vec)) % self.n for row in self.inv])

    def top(self, p, audit=False):
        n, r = self.n, self.r
        require(p % r == 1 and n % p)
        _, v = symbol(p, r, r)
        self.cost['terms'] += p-2
        # 整数循环卷积树。中间系数不必扩成模 n 的全宽字。
        pieces = []
        for a in self.H:
            row = [0]*r
            for j, x in enumerate(v):
                row[a*j % r] = x
            pieces.append(fmpz_poly(row))
        while len(pieces) > 1:
            nxt = []
            for i in range(1, len(pieces), 2):
                z = pieces[i-1]*pieces[i]
                nxt.append(z.truncate(r)+z.right_shift(r))
            pieces = nxt+(pieces[-1:] if len(pieces) % 2 else [])
        raw = self.C([int(x) % n for x in pieces[0].coeffs()])
        b = self.coords(raw)
        J = self.convert(b)
        ni = pow(n, -1, r)
        S = self.convert([b[self.slot[ni*i % r]] for i in self.rep])
        self.cost['tops'] += 1
        self.cost['squares'] += n.bit_length()-1
        self.cost['multiplies'] += n.bit_count()-1
        if audit:
            require(J.compose_mod(self.eta, self.phi) == raw % self.phi)
            require(raw.pow_mod(n, self.phi) == S.compose_mod(self.eta, self.phi))
        require(J.pow_mod(n, self.mod) == S)


def covers(b, u, m, d, r, h, ps):
    # 对真子域用相对类数公式与投影符号矩阵的 Hadamard 界。
    F = 2*r*(h*h*m)**m
    I = m//d
    while u < (b+1)//2:
        v = min((b+1)//2, u+max(1, u//16))
        t = (m*(u-1)-1)//ps[-1].bit_length()
        L = I+root_up(ceil(4*m*I*v*(b-u), 3))
        # 在大导子参数中允许减少 t，避免末档组合数过早饱和。
        t = min(t, m*up(b, 398, 1000)*isqrt(u))
        if t < 1 or comb(m*len(ps)+t-1, t) <= F << L:
            return False
        u = v
    return True


def parameters(n, finite=False):
    b = n.bit_length()
    if finite:
        # 有限版只固定公开形状，素数表、方向和所有门槛仍由验方重算。
        return 63, 1, 10010, 271, 3, 260000, 83
    u = up(b, 80)
    k, e = small_parameters(b, u)
    R, X, P = up(b, 143), up(b, 288), up(b, 90)
    table = set(primes(X))
    ts = [t for t in primes(up(b, 70)) if t >= up(b, 69)]
    for r in primes(2*R):
        if r < R or r % 4 != 3 or n % r == 0:
            continue
        for t in ts:
            if (r-1) % t or (r-1) % (t*t) == 0:
                continue
            for h in (t, (r-1)//(2*t)):
                d = signed_order(pow(n, h, r), r)[0]
                if d >= up(b, 21) and sum(j in table for j in range(1, X+1, r)) >= P:
                    return u, k, e, r, h, X, P
    raise Reject()


def verify(n, cert, cost=None, finite=False):
    if type(n) is not int or n < 5 or n % 2 == 0 or type(cert) is not str:
        return False
    if cost is None:
        cost = Counter()
    try:
        b = n.bit_length()
        u, k, e, r, h, X, P = parameters(n, finite)
        require(u < (b+1)//2 and len(cert) == 2*k*b and not set(cert)-set('01'))
        require(2*k*b <= 8*(3+b*(6*(b+2)+20)) and not perfect(n, cost))
        digits = [int(cert[i:i+b], 2) for i in range(0, len(cert), b)]
        kummer(n, k, e, u, digits, cost)
        ps = [p for p in primes(X) if p % r == 1][:P]
        require(len(ps) == P)
        K = Period(n, r, h, cost)
        require(covers(b, u, K.m, K.d, r, h, ps))
        for p in ps:
            K.top(p)
        return True
    except Reject:
        return False


def generate(n, coins=None, cost=None, finite=False):
    if type(n) is not int or n < 5 or n % 2 == 0:
        return None
    b = n.bit_length()
    try:
        _, k, *_ = parameters(n, finite)
    except Reject:
        return None
    bits = 2*k*b+2
    if coins is None:
        coins = randbits(bits)
    if type(coins) is not int or not 0 <= coins < 1 << bits:
        return None
    z = coins % (n**(2*k))
    digits = []
    for _ in range(2*k):
        z, a = divmod(z, n)
        digits.append(format(a, '0%db' % b))
    cert = ''.join(digits)
    if verify(n, cert, cost, finite):
        return cert
