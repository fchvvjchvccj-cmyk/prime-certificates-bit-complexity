"""独立整模测试接受集合、投影和实际大阶。GMP 只作候选筛，最终按单迹判据验证。"""
from math import gcd
from sys import argv
from lucas_ray_math import dickson
from lucas_ray_check import power


def companion(x, k, n):
    a, b = 0, 1
    for t in bin(k)[2:]:
        u = (b*b-a*a) % n
        if t == "0":
            a, b = a*(2*b-x*a) % n, u
        else:
            a, b = u, b*(x*b-2*a) % n
    return a


def bijective():
    counts = [0, 0, 0]
    for n in range(5, 190):
        if gcd(n, 6) != 1:
            continue
        for r in (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 21, 36, 49):
            forward, reverse = {}, {}
            for x in range(n):
                d = dickson(x, r, n)
                f = companion(x, r, n)
                assert (d*d-(x*x-4)*f*f-4) % n == 0
                counts[0] += 1
                if d == 1:
                    y = (1-(x+2)*f)*((n+1)//2) % n
                    assert (2-x)*(y*y-y+1) % n == 3
                    assert gcd((x*x-4)*f, n) == 1
                    reverse[x] = y
                    counts[1] += 1
            for y in range(n):
                q = y*y-y+1
                u, v = power((y, 1), r, n)
                if (u+v) % n == 0:
                    assert gcd(q, n) == 1
                    x = (2-3*pow(q, -1, n)) % n
                    forward[y] = x
                    assert reverse[x] == y
                elif gcd(q, n) > 1:
                    counts[2] += 1
            assert all(forward[y] == x for x, y in reverse.items())
    print("环元素、接受、非单位拒绝", *counts)


def find(limit):
    from ctypes import CDLL, Structure, c_int, c_void_p, byref

    class Mpz(Structure):
        _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]

    gmp = CDLL("libgmp.so.10")
    z = Mpz()
    gmp.__gmpz_init(byref(z))
    total = 0
    found = []
    try:
        for j in range(2, limit+1):
            if j % 6 not in (2, 4, 5):
                continue
            total += 1
            h = 6**j
            n = h**4+h*h-1
            assert not gmp.__gmpz_set_str(byref(z), hex(n).encode(), 0)
            if not gmp.__gmpz_probab_prime_p(byref(z), 6):
                continue
            x = -pow(13, -1, n) % n
            y = dickson(x, h**3+h, n)
            assert dickson(y, h//6, n) == 1
            assert dickson(x, (n+1)//6, n) == 1
            print("通过", j, n.bit_length(), "原阶至少", (h*h).bit_length(), "位", flush=True)
            found.append(j)
    finally:
        gmp.__gmpz_clear(byref(z))
    print("筛查", total, "命中", found)


if __name__ == "__main__":
    if argv[1] == "rings":
        bijective()
    else:
        find(int(argv[1]))
