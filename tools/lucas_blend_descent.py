"""不假设素因子，独立按判别式与逆递推核对方向分解。"""
from math import isqrt


def direct(limit):
    for h in range(2, limit+1):
        for k in range(-h-2, h+3):
            disc = (k*k+4)*h*h+4*(1-k)
            r = isqrt(disc)
            if r*r != disc or (r-k*h) % 2:
                continue
            a, b = (r-k*h)//2, (r+k*h)//2
            if a > 0 and b > 0 and b*h > 2:
                yield h, k, a, b


def reverse(limit):
    d = 1
    while d*(d*d-1) <= limit:
        for sign in (-1, 1):
            k = 1+sign*d*d
            if not k:
                continue
            u, h, j = d, d*abs(k), 2
            while h <= limit:
                if (j % 2 == 1) == (sign == 1):
                    a, b = u, u+abs(k)*h
                    yield (h, k, a, b) if k > 0 else (h, k, b, a)
                u, h, j = h, u+abs(k)*h, j+1
        d += 1
    u, h = 1, 2
    while h <= limit:
        if h > 2:
            yield h, -4, u+4*h, u
        u, h = u+4*h, 4*u+17*h


def smooth(n):
    for q in (2, 3):
        while n % q == 0:
            n //= q
    return n == 1


if __name__ == "__main__":
    cap = 2400
    pairs = set(direct(cap))
    assert pairs == set(reverse(cap))
    for h, k, a, b in pairs:
        assert (1+a*h)*(b*h-1) == h**4+h*h-1 and b-a == k*h
    assert {h for h, *_ in pairs if smooth(h)} == {6, 24}
    print("上限、带方向分解数", cap, len(pairs))
    print("边界", sorted(p for p in pairs if p[0] <= 38))
