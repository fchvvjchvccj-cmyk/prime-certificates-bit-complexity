"""按列复算双栈递推，在小输入上独立检查命中和全部素因子。"""

from math import gcd, isqrt


def factors(n):
    for p in range(2, isqrt(n) + 1):
        if n % p:
            continue
        yield p
        while n % p == 0:
            n //= p
    if n > 1:
        yield n


def check(n, k):
    assert n > 5 and n % 2 and k >= 3
    b = n.bit_length()
    m = b // k + 1
    mask = (1 << k) - 1
    v = n % 4 == 3
    x, c, d = (3, 4, 2) if v else (2, 0, 1)
    z = n - d
    frame = [(0, 0, (n >> (j * k)) & mask, 0, False) for j in range(m)]
    frame[0] = (x, x + c, frame[0][2] - d, 0, True)
    frame.extend([(0, 0, 0, 0, False)] * m)

    def track(idx):
        return sum(row[idx] << (k * j) for j, row in enumerate(frame))

    assert track(2) == z
    load = b + 3 + 4 * (4 * k + 2) * m
    cost = 4 * (4 * k + 2) * len(frame) + 4
    s = rounds = 0
    while x < z:
        scans = 0
        while True:
            scans += 1
            a = carry = prev = 0
            passed = mark = False
            last = True
            for j, (f, y, t, acc, hot) in enumerate(frame):
                if passed and f:
                    last = False
                if hot:
                    passed = True
                    a = f
                acc += carry + a * y
                frame[j] = (f, prev, t, acc & mask, mark)
                prev, mark, carry = y, hot, acc >> k
            assert passed and not carry
            if last:
                break
        assert scans == (x.bit_length() + k - 1) // k
        x *= x + c
        assert track(3) == x
        carry = c
        cmp = 0
        for j, (_, _, t, acc, _) in enumerate(frame):
            if t != acc:
                cmp = 1 if acc > t else -1
            val = acc + carry
            frame[j] = (acc, val & mask, t, 0, j == 0)
            carry = val >> k
        assert cmp == (x > z) - (x < z) and track(2) == z
        rounds += scans + 1
        s += 1
    total = load + rounds * cost + s
    if b >= 131072 and k == 16384:
        assert 49 * total <= b * b
    h = 1 << (s + 1 + v)
    if x == z:
        assert pow(n, 2, h) == 1
        assert h * gcd(h, n - 1) == (2 * h if v else h * h)
        if b <= 20:
            assert all(p % h in {1, n % h} for p in factors(n))
    return x == z, s, h if x == z else None, load, rounds, total


def main():
    hits = []
    for n in range(7, 1 << 14, 2):
        outcomes = [check(n, k) for k in (3, 4, 5, 7, 13, 14)]
        assert len({o[:3] for o in outcomes}) == 1
        if outcomes[0][0]:
            hits.append(n)
    assert hits == [17, 23, 257, 527]
    print("small", len(range(7, 1 << 14, 2)) * 6, "hits", hits)
    t = 5
    for _ in range(16):
        t = t * t - 2
    for name, n in (("power", (1 << 131072) + 1), ("trace", t),
                    ("overshoot", t + 4), ("boundary", (1 << 131072) - 1),
                    ("E3", (1 << 220729) - 1)):
        out = check(n, 16384)
        assert out[0] == (name in ("power", "trace"))
        print(name, n.bit_length(), *out)


if __name__ == "__main__":
    main()
