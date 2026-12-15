"""模十九局部证据的独立算术对照。卷积、试除和取模均不作为机器单步。"""

from math import gcd
from factor_frame import is_prime

U = [-2, -1, 4, -3, -5, 5, 3, -4, 1, 2] + [0]*9
V = [0, -1, 0, 1, -1, -1, 1, 0, -1, 0] + [0]*9


def cyc(a, b):
    return [sum(a[i]*b[(j-i) % 19] for i in range(19)) for j in range(19)]


def period(n):
    return next(i for i in range(1, 19) if pow(n, i, 19) == 1)


def orbit(n, p):
    return any(pow(n, i, 19) == p % 19 for i in range(period(n)))


def check():
    vv = cyc(V, V)
    assert min(vv) == -4 and max(vv) == 6
    assert sum(U) == 0 and sum(V) == -2
    count = valid = 0
    for x in range(1, 129):
        for y in range(1, 65):
            n = x*x+19*y*y
            count += 1
            a = (n.bit_length()+1)//2+1
            H = 1 << a
            assert x+5*y < H
            left = [H+y*u+x*v for u, v in zip(U, V)]
            right = [H+y*u-x*v for u, v in zip(U, V)]
            assert min(left+right) >= 0 and max(left+right) < 2*H
            assert cyc(left, right) == [19*H*H+4*y*y-n*k for k in vv]
            if gcd(n, 38*y) != 1 or period(n) != 9:
                continue
            valid += 1
            m, p = n, 2
            while p*p <= m:
                if m % p == 0:
                    assert orbit(n, p)
                    while m % p == 0:
                        m //= p
                p += 1
            if m > 1:
                assert orbit(n, m)
    print("范数对照、满足单位及阶条件", count, valid)
    assert period(77) == 1 and 77 == 1+19*2**2 and not orbit(77, 7)
    assert period(9) == 9 and (3**2+19*3**2) % 9 == 0 and not orbit(9, 3)
    assert period(35) == 9 and not is_prime(35) and orbit(35, 5) and orbit(35, 7)
    found = []
    for t in range(5, 18):
        n = 4**t+475
        assert (period(n) == 9) == (t % 3 != 0)
        if t % 3 and is_prime(n):
            found.append((t, n))
    assert [t for t, _ in found] == [5, 10, 17]
    print("小范围命中素数", found)
    t = 65536
    n = 4**t+475
    assert n % 17 == 0 and period(n) == 9 and orbit(n, 17)
    print("大合数位长、读入步数、两侧绝对值上界位宽", n.bit_length(),
          2*n.bit_length()+1, (n.bit_length()+1)//2+1)


if __name__ == "__main__":
    check()
