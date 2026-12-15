"""核对小进位三次式。只用整数关系，不生成研究台证书。"""
from math import isqrt


def visible(n, f):
    return next((x for x in range(1, (isqrt(n) - 1) // f + 1) if n % (f*x + 1) == 0), None)


def cubic(a):
    return a*a*(a-1)


def check():
    passed = exceptions = 0
    for f in range(2, 2049, 2):
        for u in range(1, isqrt(f)+1):
            n = f**3*u + f + 1
            x = visible(n, f)
            y = next((a for a in range(2, isqrt(u)+2) if cubic(a) == u), None)
            assert x == y, (f, u, n, x, y)
            passed += 1
            exceptions += (x is not None)
    print("even_F", passed, "hits", exceptions)
    count = tried = 0
    for m in range(1, 16):
        f = 2**m
        for k in range(0, (5*m)//2 + 1):
            n = f*(2**k+1)+1
            x = visible(n, f)
            assert (x is not None) == (k == 2*m+2), (m, k, n, x)
            count += 1
            if k % 2 and k >= 2*m and m <= 8:
                a = next((z for z in range(2, 128) if pow(z, (n-1)//2, n) == n-1), None)
                print("test", m, k, n, "negative", a)
                tried += 1
    print("dyadic", count, "witness_samples", tried)
    for m in range(1, 14):
        for k in range(1 + (5*m)//2, 5*m, 1):
            if k % 2 == 0:
                continue
            n = 2**m * (2**k + 1) + 1
            x = visible(n, 2**m)
            if x:
                print("outside", m, k, n, x, 2**m*x+1)
                break


if __name__ == "__main__":
    check()
