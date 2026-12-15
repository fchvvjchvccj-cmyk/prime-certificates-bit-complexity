"""复算新版请求轨迹，对照 R0088，核对提前判零和短字范围。"""
from itertools import product
from math import gcd
from prefix_order import prefix, small_prime


def trace(n, a, table, auth=small_prime, verbose=False):
    e, f, c, seen = n-1, 1, 1, False
    cut = (n.bit_length()+1)//2
    powers, cert = [], []
    pay = zero = None
    it = iter(table)
    while f.bit_length() <= cut:
        if e.bit_length() <= cut:
            stop = "short"
            break
        q = next(it, None)
        if q is None:
            stop = "empty"
            break
        if q < 2 or e % q or (e//q) % f:
            stop = "invalid"
            break
        powers.append(e//q)
        v = pow(a, e//q, n)
        if v == 1:
            e //= q
            seen = True
        else:
            cert.append(q)
            if not auth(q):
                stop = "auth"
                break
            f *= q
            c = c*(v-1) % n
            if c == 0 and zero is None:
                zero = len(powers)
        if verbose:
            print("q,e,f,c,seen", q, e, f, c, seen)
    else:
        if not seen:
            powers.append(e)
        if seen or pow(a, e, n) == 1:
            pay, stop = c, "gcd"
        else:
            stop = "main"
    report = prefix(n, a, table, auth)
    assert (powers, cert, pay) == (report.powers, report.certify, report.gcd)
    assert report.yes == (zero is None and pay is not None and pay != 0)
    assert pay is None or gcd(n, pay) in (1, n)
    if verbose:
        print(stop, powers, cert, pay, "首次零积", zero)
    return stop, zero, report


def check(n, a, table, expected, auth=small_prime):
    w = 1 + 3*n.bit_length()//8
    assert 2**w <= a < 2**(w+1)
    if n < 10000:
        assert not small_prime(n)
    print("n,w,i", n, w, a-2**w)
    stop, zero, report = trace(n, a, table, auth, True)
    assert stop == expected and not report.yes
    return zero


def main():
    n = (256**19-1)//255
    a = 2**55
    assert n % ((16**19-1)//15) == 0 and (n-1) % 152 == 0
    assert pow(a, 152, n) == 1 and all(pow(a, j, n) != 1 for j in [76, 8])
    check(n, a, [2]*9, "invalid")
    check(n, a, [2]*8, "empty")
    check(n, a, [2]*6, "auth", lambda _: False)
    check(n, a, [(n-1)//152], "short")
    check(n, a, [1], "invalid")
    check(561, 19, [2]*4+[5, 7], "gcd")
    assert check(561, 19, [5]+[2]*4+[7], "gcd") == 3
    check(561, 19, [7, 5]+[2]*4, "gcd")
    assert check(561, 20, [2]*4+[5, 7], "gcd") == 5
    check(561, 21, [2]*4+[5, 7], "main")
    # 穷举短表，允许合数、不整除、非法项和重复项。
    count = 0
    for n in range(17, 256, 2):
        w = 1 + 3*n.bit_length()//8
        for a in range(2**w, 2**(w+1)):
            for table in product([1, 2, 3, 4, 5, 7], repeat=3):
                trace(n, a, table)
                count += 1
    print("对照条数", count)


if __name__ == "__main__":
    main()
