"""逐列复核不等长分割、回退和六次根判据。直接幂只作算术对照。"""

from math import gcd
from factor_frame import budgets, cycle, is_prime, span, value, words


def extract(n, word, width):
    j = 2 * span(width, 3**6)
    den = 3**(3*j)
    rows = words(n, word, width)
    rem = cycle(rows, width, True, False, 0, den)
    i = 0
    while not rem:
        rem = cycle(rows, width, False, False, 3**(2*j), den)
        i += 1
    g = gcd(den, rem)
    l = 0
    while g > 1:
        g, r = divmod(g, 3)
        assert r == 0
        l += 1
    mul = 3**(l//2)
    assert cycle(rows, width, False, True, mul, mul**2) == 0
    z, v, saved, lead, copy = [value(rows, t, width) for t in range(5)]
    k = 3*j*i+l
    u, r = divmod(n-1, 3**k)
    assert not r and u % 3 and (saved, copy) == (n, word)
    assert z == u*3**l and v == u*3**(k % 2)
    tail = 3**(j*i+l//2)
    assert lead == 3**(2*j*i+l//2) and lead*tail*v == n-1
    assert tail <= lead <= tail**2 and lead >= 3**(k//2)
    take = False
    for _, a, _, b, _ in rows:
        if a != b:
            take = a < b
    assert take == (v < lead)
    if not take:
        for t, (_, _, a, _, b) in enumerate(rows):
            rows[t] = 0, 0, a, b, b
        assert rows == words(n, word, width)
    return take, v < 3**(k//2), lead, tail, v, j, i


def check():
    runs = calls = new = primes = 0
    first = None
    for width in (10, 13, 19, 20):
        for n in range(3, 65536, 2):
            runs += 1
            take, old, lead, tail, v, _, _ = extract(n, n//2, width)
            assert take or not old
            if not take:
                continue
            prime = is_prime(n)
            new += int(not old)
            primes += int(not old and prime)
            for a in range(1, min(n, 33)):
                calls += 1
                y = pow(a, v//2*lead, n)
                z = pow(y, tail//3, n)
                hit = y not in (1, n-1) and (z in (1, n-1) or
                    (z*z+1-z) % n == 0 or (z*z+1+z) % n == 0)
                x = pow(a, v*lead, n)
                assert hit == (x != 1 and pow(x, tail, n) == 1)
                assert hit == (prime and x != 1)
                if hit and not old and first is None:
                    first = width, n, a, v, lead, tail
    print("逐列、逐底数、新增、新增素数、首例", runs, calls, new, primes, first)
    assert first
    n = 3**60000 * (2*3**30000+2)+1
    b = n.bit_length()
    w = 1+6*b.bit_length()*(b.bit_length()+1)
    width = 16384
    take, old, lead, tail, v, j, i = extract(n, 8*2**w+3, width)
    assert take and not old and n % 5 == 0
    limbs = (b+width+1)//width
    bill = (i+3)*((20*width+8)*limbs+4)
    assert 512*(bill+8) <= b*b
    print("合数提取对照 b,w,j,i,N,提取费,V,两指数位长", b, w, j, i, limbs,
          bill, budgets(b)[1], (v//2*lead).bit_length(), (tail//3).bit_length())


if __name__ == "__main__":
    check()
