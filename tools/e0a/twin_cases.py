"""独立对照四次同余、双栈计数和素位长全一数的计分上界。"""

from math import gcd, isqrt


def form(a, b):
    return b**4 + 13 * a**2 * b**2 + 9 * a**4


def words(n):
    return bin(n)[2:][::-1] if n else ""


def table(bits):
    # 每行依次给出所需位、下一状态。间隙另用 B 计数。
    fixed = {
        0: ("1", 1), 1: ("0", 2), 2: ("0", 3), 3: ("0", 4),
        5: ("0", 6), 6: ("1", 7), 7: ("1", 8),
        9: ("0", 10), 10: ("0", 11), 11: ("1", 12),
    }
    a, b = [], []
    pc, i, t = 0, 4, 0
    for bit in bits:
        t += 2
        a.append(bit)
        if pc == 4:
            if bit == "0":
                b.append(True)
                i = (i + 1) % 18
                t += 1
            else:
                pc = 5 if i in (0, 12) else -1
        elif pc == 8:
            if bit == "0":
                t += 1
                if not b:
                    pc = -1
                else:
                    b.pop()
            else:
                pc = 9
        else:
            expected, nxt = fixed.get(pc, ("", -1))
            pc = nxt if bit == expected else -1
    ok = pc == 12 and not b
    t += 2 + len(b)
    b.clear()
    assert "".join(reversed(a)) == bits[::-1] and not b
    assert t <= 4 * len(bits) + 2
    return ok, t


def reference(bits):
    if len(bits) % 2 or len(bits) < 12:
        return False
    j = (len(bits) - 4) // 2
    return j % 18 in (12, 0) and int(bits[::-1], 2) == form(1 << (j // 2), 1)


def check_parser():
    count = 0
    for n in range(1 << 16):
        w = words(n)
        assert table(w)[0] == reference(w)
        count += 1
    hits = 0
    for j in range(4, 101):
        w = words(1 + 13 * 2**j + 9 * 4**j)
        for sample in [w] + [w[:i] + str(1 - int(w[i])) + w[i + 1:] for i in range(len(w))]:
            ok, t = table(sample)
            assert ok == reference(sample)
            count += 1
            if ok:
                assert t == 2 * len(sample) + 2 * (j - 4) + 2
                hits += 1
    print("parser", count, "hits", hits)
    for j in (12, 18, 30, 36, 65538, 65550):
        n = form(1 << (j // 2), 1)
        w = words(n)
        ok, t = table(w)
        assert ok == reference(w)
        if ok:
            assert len(w) == 4 * (j // 2 + 1)
            assert n % 7 == 2 and n % 19 in (4, 17)
        print("sample", j, len(w), ok, t, n % 7, n % 19)
        if j <= 18:
            f = next((i for i in range(2, isqrt(n) + 1) if n % i == 0), None)
            print("trial", n, f)


def check_roots():
    count = hits = 0
    for n in range(5, 1501):
        if gcd(n, 6) != 1:
            continue
        squares = {x * x % n for x in range(n)}
        ok = -7 % n in squares and -19 % n in squares
        roots = [a for a in range(n) if form(a, 1) % n == 0]
        assert ok == bool(roots) == any(form(2, u) % n == 0 for u in range(n))
        for a in roots:
            assert gcd(n, a) == 1
            for sign, h in ((1, 7), (-1, 19)):
                assert ((3 * a * a + sign)**2 + h * a * a) % n == 0
        count += 1
        hits += ok
    print("roots", count, "hits", hits)


def check_factor():
    n = 2**147503 - 1
    assert n % 295007 == 0
    assert all(295007 % i for i in range(2, isqrt(295007) + 1))
    s, u = 724067689613857, 12869402001
    a, b, c = 2 * s * u, (2**73751 - 1) // s, (2**73751 + 1) // u
    assert a * b * c == n - 1 and gcd(a, b * c) == gcd(b, c) == 1
    assert max(a, b, c)**2 < 2**147435
    print("factor", (c**2).bit_length() - 1, ((295007 - 1)**2).bit_length() - 1)


if __name__ == "__main__":
    check_parser()
    check_roots()
    check_factor()
