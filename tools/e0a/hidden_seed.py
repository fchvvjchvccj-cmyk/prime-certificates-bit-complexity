"""独立构造有两个大素因子的余因子。分解只用于寻找真值和独立回归。"""
from flint import fmpz
from math import gcd
from pathlib import Path

H, F = 3**108, 2**193
base = H << 178


def pock(p):
    # 只需已知的二部和三部超过平方根。
    assert (p-1) % base == 0 and base**2 > p
    for l in (2, 3):
        assert any(pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//l, p)-1, p) == 1
                   for a in range(2, 128))


def sample(k):
    d = base*k
    p, q = d+1, 4*d+1
    C = p*q
    n = F*C-1
    assert C >= 2**768 and C <= F**4 < 16*C and C**2 <= H**9 < 3**9*C**2
    return n, C, p, q


def search():
    cp = Path("checkpoints/hidden-seed.txt")
    k = int(cp.read_text()) if cp.exists() else (2**383+base-1)//base
    small = [p for p in range(5, 110) if fmpz(p).is_prime()]
    sieves = [(p, base % p, F % p) for p in small]
    while True:
        n, C, p, q = sample(k)
        if fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime() and fmpz(n).is_probable_prime():
            pock(p)
            pock(q)
            cp.write_text(str(k))
            Path("checkpoints/hidden-public.txt").write_text(f"{n} {C} {F} {H}\n")
            print("k", k, "C bits", C.bit_length(), "n bits", n.bit_length())
            return
        k += 1
        if k % 100000 == 0:
            cp.write_text(str(k))
        while True:
            for l, b, f in sieves:
                u = k*b % l
                v = (u+1)*(4*u+1) % l
                if not v or f*v % l == 1:
                    break
            else:
                break
            k += 1
            if k % 100000 == 0:
                cp.write_text(str(k))


if __name__ == "__main__":
    search()
