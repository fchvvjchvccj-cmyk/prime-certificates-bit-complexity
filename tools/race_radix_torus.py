"""检验两种随机投影的像数和试错率。素数只用于检验概率公式的前提。"""
from math import gcd, isqrt
from race_twist_probe import trace, check


def exact(a, h, p):
    return trace(a, h, p) == 2 and all(
        trace(a, h//q, p) != 2 for q in range(2, h+1)
        if h % q == 0 and all(q % j for j in range(2, isqrt(q)+1)))


def one_chain(u, h, p):
    # 一次批量求逆，同时得到两个分母的倒数。
    d = (u*u-3) % p
    w = pow(6*u*d, -1, p)
    t = 2*(d+6)*(6*u*w % p) % p
    e = (p+1)//(4*h)
    a, b = 2, t
    for bit in bin(e)[2:]:
        c = (a*b-t) % p
        a, b = (c, (b*b-2) % p) if bit == "1" else ((a*a-2) % p, c)
    z = (d*b-(d+6)*a)*(w*d % p) % p
    check((-3*z*z-2-(2-a*a)) % p == 0)
    return (-3*z*z-2) % p


def test(p, h):
    t = pow(-3, (p+1)//4, p)
    check(t*t % p == p-3)
    k = (p+1)//(2*h)
    c = (p+1)//h
    while c % 2 == 0:
        c //= 2
    new = old = square = 0
    for u in range(p):
        a = trace(u, k, p)
        z = -t*a*pow(3, -1, p) % p
        check((-3*z*z-2-trace(u, 2*k, p)) % p == 0)
        square += exact((-3*z*z-2) % p, h, p)
        old += exact(trace(-3*u*u-2, c, p), h, p)
        if u:
            new += exact(one_chain(u, h, p), h, p)
    phi = sum(gcd(i, h) == 1 for i in range(h))
    check(square == new == k*phi and old == c*phi)
    return old, square, new


if __name__ == "__main__":
    count = 0
    for p in range(7, 700, 12):
        if any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        for h in range(3, p+2, 2):
            if (p+1) % h == 0:
                test(p, h)
                count += 1
    print("小素数与全部可用奇阶对", count)
    for v in range(2, 10):
        for c in range(1, 200, 2):
            p = 7*c*2**v-1
            if p % 3 == 1 and all(p % q for q in range(2, isqrt(p)+1)):
                print(v, p, test(p, 7), "固定种子", exact(one_chain(1, 7, p), 7, p), flush=True)
                break
