"""比较固定证据图和分母次数。整数格搜证只用于生成，验证重新执行整除和高度检查。"""
from itertools import combinations
from math import comb, isqrt, prod, gcd
from cubic_band import reduce_basis
from cubic_rank import F, N0, choose, generate, alpha, cg


def taylor(row, t, n, r, i):
    return sum(a*comb(j, i)*n**max(0, t-j)*r**(j-i)
               for j, a in enumerate(row) if j >= i)


def form(n, f, r, h, t, U, V):
    weights = [U**max(0, i-t)*V**max(0, t-i) for i in range(h+1)]
    basis = []
    for j in range(h+1):
        row = [0]*(h+1)
        row[j] = f**(h-j)
        for i in reversed(range(j)):
            m = f**(h-i)
            row[i] = (-taylor(row, t, n, r, i)*pow(n**max(0, t-i), -1, m)) % m
            if row[i]*2 > m:
                row[i] -= m
        basis.append([x*y for x, y in zip(row, weights)])
    for z in reduce_basis(basis):
        row = [x//y for x, y in zip(z, weights)]
        assert all(taylor(row, t, n, r, i) % f**(h-i) == 0 for i in range(h))
        if not 0 < sum(abs(x)*y for x, y in zip(row, weights)) < f**h:
            continue
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if all(taylor(row, t, n, x, 0) % p for x in range(p)):
                return row, p
    return None


def degrees(n, f, D):
    U, V = n//(2*D+1), n//(isqrt(D)-1)
    for h, t in [(3, 1), (4, 1), (4, 2), (6, 1), (6, 2), (6, 3)]:
        forms = [form(n, f, r, h, t, U, V) for r in (n % f, n*n % f)]
        forced = (h+1)**(h+1)*V**(t*(t+1)//2)*U**((h-t)*(h-t+1)//2) < f**(h*(h+1)//2)
        if all(forms):
            size = sum(sum(abs(x).bit_length()+1 for x in a) for a, _ in forms)
            print('degree,forced,bits before framing,tests', h, t, forced, size, [p for _, p in forms])
        else:
            print('no pair in reduced rows', h, t, forced)


def strict(points, strong):
    # 各条加法链共用同一基点的幂。直接等式比一般射影标量等式更严格。
    chains = {1009: [2, 4, 8, 9, 18, 27], 7: [2], 97: [2, 3, 4, 8],
              1519: [2, 4, 8, 10, 16, 32, 33]}
    s = m = minor = 0
    joint = 1
    for q, u in points.items():
        bank = {1: u}
        for i in chains[q]:
            a = next(j for j in reversed(sorted(bank)) if j <= i-j and i-j in bank)
            bank[i] = cg.mul(bank[a], bank[i-a])
            s += a == i-a
            m += a != i-a
        a, b = alpha(cg.n, q)
        assert bank[a] == cg.sig(bank[-b])
        v = u[1]
        if strong and q == 1519:
            w = cg.sig(bank[2])
            v = u[0]*w[1]-u[1]*w[0]
            minor += 1
        joint = joint*v % cg.n
    assert gcd(joint, cg.n) == 1
    return s, m, len(points)+minor, 6*s+9*m+2*minor+len(points)-1


def select(n):
    result = []
    for mode in 'DABCE':
        ms = choose(n, mode)
        paths = [[ms]]
        if len(ms) > 1:
            paths.append([[x] for x in ms])
        if len(ms) == 3:
            paths.extend([[list(pair), [x for x in ms if x not in pair]] for pair in combinations(ms, 2)])
        for path in paths:
            g, points = generate(ms, path)
            v = strict(points, mode == 'A')
            # 这里的分数只比较这批算术图。生成器也执行一次验证。
            encoded = 93*len(ms) + 7*(mode in 'ABD') + 260*(mode == 'D')
            discover = (18+11)*(mode in 'ABD')
            score = (g.size()+2*v[-1]+discover, encoded, g.linear+g.sigma+2*v[2])
            result.append((score, mode, path, g.counts(), v))
        print('best in class', min(x for x in result if x[1] == mode))
    print('selected', min(result))


if __name__ == '__main__':
    select(N0)
    degrees(N0, F, F*7*49)
