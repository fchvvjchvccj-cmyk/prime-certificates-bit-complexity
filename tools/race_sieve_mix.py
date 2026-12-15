"""双侧分档。固定维约数终检按 E0a 的三角基构造，逐窗独立检查短向量。"""
from math import comb, gcd, isqrt, prod
from flint import fmpz_mod_poly_ctx, fmpz_mat, fmpz_poly, fmpz
from race_sieve import trace, jacobi, Counter


def least(n, cap, cost):
    # 不在合数环中除以非单位。先找第一个有公因子的块，再在该块逐项检查。
    if n == 1 or cap < 2:
        return
    c = fmpz_mod_poly_ctx(n)
    m = isqrt(cap)
    row = [c([i, 1]) for i in range(1, m+1)]
    while len(row) > 1:
        row = [row[i]*row[i+1] for i in range(0, len(row)-1, 2)] + (row[-1:] if len(row)%2 else [])
    points = list(range(0, cap, m))
    cost["tree_leaves"] += m
    cost["points"] += len(points)
    values = row[0].multipoint_evaluate(points)
    for j, v in zip(points, values):
        cost["gcd"] += 1
        if gcd(int(v), n) > 1:
            for i in range(max(2, j+1), min(j+m, cap)+1):
                cost["small_div"] += 1
                if n % i == 0:
                    return i
            return


def labels(n, cost):
    if n <= 3 or n%2 == 0:
        return
    e = n.bit_length()-1
    cap = 1 << ((e+19)//20)
    out = []
    for sign in (-1, 1):
        a = n+sign
        while (q := least(a, cap, cost)):
            while a % q == 0:
                a //= q
                cost["strip"] += 1
            if q == 2 or q**20 > 1 << e:
                continue
            v = sum(q**1000 > 1 << (j*e) for j in range(25, 50))
            if v:
                out.append((v+24, q, sign))
    mass = 0
    L = []
    for w, q, sign in sorted(out, reverse=True):
        L.append((q, sign))
        mass += w
        if mass >= 252:
            return L


def terminal(n, M, cost, s=3, windows=32):
    # 只检查 x≡1 的整段。真根满足 x^s 整除 P(x)，且与 M 互素。
    if M < 2 or gcd(n, M) != 1:
        return False
    b = n.bit_length()
    h = (b+windows-1)//windows
    D = 2*s+1
    d = [n**max(0, s-i) for i in range(D)]
    powers = [M**(2*s-i) for i in range(D)]
    basis = []
    for j in range(D):
        row = [0]*D
        row[j] = powers[j]
        for i in reversed(range(j)):
            r = sum(comb(k, i)*row[k]*d[k] for k in range(i+1, j+1))
            row[i] = -r*pow(d[i], -1, powers[i]) % powers[i]
        basis.append(row)
    for l in range(0, b, h):
        weights = [1 << ((b-l)*max(0, s-i)+(l+h)*max(0, i-s)) for i in range(D)]
        mat = fmpz_mat([[x*w for x, w in zip(row, weights)] for row in basis])
        reduced = mat.lll()
        cost["lll"] += 1
        r = [int(reduced[0, i]) for i in range(D)]
        if not any(r) or sum(map(abs, r)) >= powers[0] or any(t%w for t, w in zip(r, weights)):
            return False
        coeff = [r[i]//weights[i]*d[i] for i in range(D)]
        if any(sum(comb(j, i)*coeff[j] for j in range(i, D)) % powers[i] for i in range(D)):
            return False
        cost["poly"] += 1
        for x, _ in fmpz_poly(coeff).roots():
            if 1 < x < n and n % x == 0:
                return False
    return True


def check(n, L, a, h, cost, s=3):
    if n <= 3 or not n%2 or not L or len(L) > 11 or not (0 < a < n and 0 <= h < n):
        return False
    P = Q = 1
    for q, sign in L:
        if not 2 < q < n or sign not in (-1, 1) or (n+sign)%q or P*Q%q == 0:
            return False
        # 当前小实例用试除重验。大标签需改用确定性多项式判素。
        if q > 100000 or any(q%j == 0 for j in range(2, isqrt(q)+1)):
            return False
        if sign < 0:
            P *= q
        else:
            Q *= q
    if pow(a, P, n) != 1 or trace(h, Q, n, cost) != 2:
        return False
    prod_mark = 1
    for q, sign in L:
        m = pow(a, P//q, n)-1 if sign < 0 else trace(h, Q//q, n, cost)-2
        prod_mark = prod_mark*m % n
    return bool(prod_mark) and terminal(n, P*Q, cost, s)


def make(n, word, cost, s=3):
    L = labels(n, cost)
    if not L or not 0 <= word < 1 << n.bit_length():
        return
    P = prod(q for q, sign in L if sign < 0)
    Q = prod(q for q, sign in L if sign > 0)
    for i in range(2):
        d = (word+i)%n
        if jacobi(d, n) == -1:
            if gcd(1-d, n) != 1:
                return
            v = 2*(1+d)*pow(1-d, -1, n)%n
            a = pow(d, (n-1)//P, n)
            h = trace(v, (n+1)//Q, n, cost)
            if check(n, L, a, h, cost, s):
                return L, a, h
            return


def test():
    cost = Counter()
    for m in range(2, 800):
        for k in (3, 10, 17, 100):
            assert least(m,k,cost) == next((d for d in range(2,k+1) if m%d == 0), None)
    for q in (13, 29, 53, 97):
        for i in range(1, 13):
            for j in range(2, 22):
                assert not terminal((q*i+1)*j, q, cost)
    print("controls", cost)
    for k in (145, 180):
        seed = [107,109,113,127,131,137] if k == 145 else [421,431,433,439,443,449]
        m, a = 2, 1
        for j, q in enumerate(seed):
            a += m*(((-1)**j-a)*pow(m, -1, q)%q)
            m *= q
        base = 1 << (k-1)
        for i in range(2000):
            n = base+(a-base)%m+i*m
            # 真值只用于构造测试集，实际制证从 n 重算标签。
            if not fmpz(n).is_prime():
                continue
            L = labels(n, Counter())
            if not L or len(set(sign for _, sign in L)) < 2:
                continue
            for word in range(2, 9):
                G, V = Counter(), Counter()
                c = make(n, word, G, 7)
                if c:
                    assert check(n, *c, V, 7)
                    assert not check(n, c[0], 1, 2, Counter(), 7)
                    assert not check(n, c[0]+[c[0][0]], *c[1:], Counter(), 7)
                    print(k, i, n, word, L, dict(G), dict(V))
                    break
            else:
                continue
            break
        else:
            raise AssertionError(k)


if __name__ == "__main__":
    test()
