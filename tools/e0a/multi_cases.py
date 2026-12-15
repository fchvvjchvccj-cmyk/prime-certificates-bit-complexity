"""独立核对两种子计数、共同素因子条件、短商筛及帧费用。"""
from itertools import product
from math import lcm, prod

from high_cases import factors, points


def powers(n):
    for q in factors(n-1):
        f = q
        while (n-1) % (f*q) == 0:
            f *= q
        yield q, f


def issue(n, orders, g, h):
    rows = []
    for q, f in orders:
        seed = h if pow(g, (n-1)//q, n) == 1 else g
        x = pow(seed, (n-1)//f, n)
        rows.append((q, f, x))
    return rows


def check(n, rows):
    if any(pow(x, f, n) != 1 for q, f, x in rows):
        return None
    drops = [pow(x, f//q, n)-1 for q, f, x in rows]
    nonzero = prod(drops) % n != 0
    ps = [p for p in factors(n) if all(v % p for v in drops)]
    assert nonzero == bool(ps)
    mass = lcm(*(f for q, f, x in rows))
    assert all((p-1) % mass == 0 for p in ps)
    return nonzero


def scan():
    pairs = primes = tests = 0
    worst = (1.0, 0)
    for n in range(3, 100, 2):
        orders = list(powers(n))
        prime = list(factors(n)) == [n]
        passed = 0
        for g, h in product(range(1, n), repeat=2):
            ok = check(n, issue(n, orders, g, h))
            if prime:
                cover = all(pow(g, (n-1)//q, n) != 1 or pow(h, (n-1)//q, n) != 1
                            for q, f in orders)
                assert ok == cover
            else:
                assert not ok
            pairs += 1
            passed += bool(ok)
            tests += ok is not None
        if prime:
            primes += 1
            assert 2*passed > (n-1)**2 and 8*passed > 1 << (2*n.bit_length())
            worst = min(worst, (passed/(n-1)**2, n))
    print("底数对、顶层等式通过、素数个数、最低成功比例及对应素数", pairs, tests, primes, worst)


def screen(b):
    mods = [8, 5, 7, 11, 13, 17, 19, 23, 29, 37, 47, 61]
    for i in range(1, 64):
        for y in range(1, 63//i+1):
            if all(any((4*i*r+1)*(y*r+1) % m == (pow(2, b, m)-1) % m
                       for r in range(m)) for m in mods):
                return False
    return True


def examples():
    n = (1 << 31)-1
    rows = issue(n, [(2, 2), (3, 9), (7, 7), (31, 31)], 3, 19)
    assert [x for _, _, x in rows] == [2147483646, 765383222, 1752599774, 1024]
    assert check(n, rows) and points(n, 3906, 1) == 23
    assert all(screen(b) for b in (31, 149197, 150827))
    assert not screen(11)
    late = [(2, 2, 3564), (3, 3, 346), (11, 11, 156)]
    assert all(check(3565, [r]) for r in late) and check(3565, late[:2])
    assert check(3565, late) is False
    for k, cols, m in [(16, 1, 2), (16, 3, 3), (16, 4, 3), (16384, 9, 3),
                       (16384, 10, 3), (16384, 16, 3), (16384, 19, 3)]:
        unit = (12*k+8)*cols**2+(3*k+6)*cols+1
        span = (3*k+2)*cols
        load = (m+1)*(span+1)+m
        print("块宽、列数、乘法数、固定装载及末乘总步数、动态分栈总步数",
              k, cols, m, load+m*(unit+1)+2, 3*span+1+unit+2)


if __name__ == "__main__":
    scan()
    examples()
