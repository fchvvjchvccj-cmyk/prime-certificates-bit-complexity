"""单模数判据的整数回归。多项式用无进位整乘展开，不把 Python 操作当成机器步。"""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from math import comb, gcd, isqrt, prod

from experiment import require
from reached import calls, cm
from shared import trial


def limit(b: int) -> int:
    return (b+10)**2//12


def shifts(b: int, t: int) -> int:
    return (b+1)*(isqrt(3*t)+1)//6+1+t.bit_length()


def prime(r: int) -> bool:
    return r >= 2 and all(r % j for j in range(2, isqrt(r)+1))


def order(n: int, r: int, factors: list[int]):
    """对应 smallOrder。已知 r 为素数、n%r 非零和 r-1 的完整分解。"""
    x = n % r
    require(r > 2 and x > 0 and prod(factors) == r-1, "求阶输入不合法")

    def go(y, l):
        if y == 1:
            return 1, 0
        if len(l) == 1:
            return l[0], 0
        cut = len(l)//2
        right = prod(l[cut:])
        u, a = go(pow(y, right, r), l[:cut])
        v, b = go(pow(y, u, r), l[cut:])
        return u*v, a+b+calls(right)+calls(u)

    d, count = go(x, factors)
    require((r-1) % d == 0 and pow(x, d, r) == 1, "顶幂未通过")
    require(all(d % q or pow(x, d//q, r) != 1 for q in set(factors)), "阶不最小")
    require(count <= 2*((r-1).bit_length()-1)*(len(factors).bit_length()+1), "次数越界")
    return d, count


def long_grid(n: int, r: int, width: int):
    """老查表法的小步和大步次数。只给互素输入调用。"""
    require(gcd(r, n) == 1 and width > 0, "小步要求互素")
    x, seen, base = 1, set(), n % r
    for _ in range(width):
        seen.add(x)
        x = x*base % r
    y = x
    for j in range(width):
        if y in seen:
            return False, width+j
        if j+1 < width:
            y = y*x % r
    return True, 2*width-1


def first(n: int, width: int):
    total = 0
    for r in range(width**2+1, n):
        if gcd(n, r) != 1:
            continue
        ok, c = long_grid(n, r, width)
        total += c
        if ok:
            return r, total
    raise AssertionError("试验区间没有可用模数")


def first_prime(n: int, w: int):
    total = 0
    for r in range(w+1, n):
        if prime(r) and n % r:
            d, c = order(n, r, trial(r-1))
            total += c
            if d > w:
                return r, d, c, total
    raise AssertionError("试验区间没有可用素模数")


def square(y: list[int], n: int):
    r = len(y)
    step = (2*n.bit_length()+r.bit_length()+7)//8
    raw = int.from_bytes(b"".join(v.to_bytes(step, "little") for v in y), "little")
    z = (raw*raw).to_bytes(step*r*2, "little")
    def take(j):
        return int.from_bytes(z[j*step:(j+1)*step], "little")
    return [(take(i)+take(i+r)) % n for i in range(r)]


def linear(y: list[int], n: int, a: int):
    return [(y[i-1] + v*a) % n for i, v in enumerate(y)]


def row(n: int, r: int, a: int, check_reference=False):
    """算一次 n−1 次幂，最后的乘一次线性式独立收费。"""
    require(1 <= a and a+1 < n and 1 < r, "平移参数超界")
    y = [a, 1] + [0]*(r-2)
    for bit in bin(n-1)[3:]:
        y = square(y, n)
        if bit == "1":
            y = linear(y, n, a)
    passed = sum(y) % n == 1
    require(passed == (pow(a+1, n-1, n) == 1), "前驱系数和不符合标量幂")
    if check_reference:
        ref = [0]*r
        for j in range(n):
            ref[j % r] = (ref[j % r]+comb(n-1, j)*pow(a, n-1-j, n)) % n
        require(ref == y, "展开系数错误")
    if not passed:
        return "系数和"
    target = [a]+[0]*(r-1)
    target[n % r] = (target[n % r]+1) % n
    return "通过" if linear(y, n, a) == target else "多项式"


@dataclass
class Trace:
    stage: str
    rows: int
    squares: int
    linear: int


def run(n: int, r: int, check_reference=False):
    b = n.bit_length()
    m = shifts(b, r)
    require(4 <= m < r < n, "平移范围错误")
    for a in range(1, m+1):
        s = row(n, r, a, check_reference)
        if s != "通过":
            break
    return Trace(s, a, a*((n-1).bit_length()-1), a*(n-1).bit_count()-int(s == "系数和"))


def small(stop: int):
    stages = Counter()
    for n in range(128, stop+1):
        b = n.bit_length()
        w = limit(b)
        f = isqrt(w)+1
        r, _ = first(n, f)
        require(all(pow(n, j, r) != 1 for j in range(1, f*f+1)), "小步大步不符")
        rp, d, _, _ = first_prime(n, w)
        require(next(j for j in range(1, rp) if pow(n, j, rp) == 1) == d, "逐次求阶不符")
        for q in sorted(set((r, rp))):
            path = run(n, q, n <= 146)
            require((path.stage == "通过") == prime(n), "小样本判定不符")
            stages[path.stage] += 1
    print("范围", (128, stop), "两个选择器去重后的行测试", dict(stages))


def proth(bits: int):
    """只依赖二幂阶判据构造有证明的对照输入。"""
    k = min(bits//2-1, max(7, 2*bits.bit_length()-6))
    power = 1 << (bits-k)
    for j in range((1 << (k-1))+1, 1 << k, 2):
        n = j*power+1
        if any(n % q == 0 for q in range(3, 512, 2)):
            continue
        if pow(2, n-1, n) != 1:
            continue
        for a in range(3, 80):
            if pow(a, (n-1)//2, n) == n-1:
                require(power**2 > n and n.bit_length() == bits, "二幂阶门槛不符")
                return n, (j, bits-k, a)
    raise AssertionError("没有取得所需位数的 Proth 对照")


def report(n: int, truth: bool, label, execute: bool):
    b = n.bit_length()
    width = isqrt(limit(b))+1
    rold, old_cost = first(n, b)
    r, cost = first(n, width)
    rp, d, final, total = first_prime(n, limit(b))
    m = shifts(b, rp)
    print("算术选择", label, "位数", b, "旧模/行/选模乘", rold, b*isqrt(rold)-1, old_cost,
          "新模/行/选模乘", r, shifts(b, r), cost, "素模/阶/行/末轮/全部", rp, d, m, final,
          total, "全宽一行", rp*b, "V", cm(b, 0), "U", cm(b, 1))
    if execute:
        path = run(n, rp)
        require((path.stage == "通过") == truth, "实算行判定不符")
        print("执行", label, path, "全写下界", (path.squares+path.linear)*rp*b)
    if truth:
        H = b*b//12
        N = sum(prime(v) for v in range(2, H+1))
        k = 0
        while H**(2*k+2) < n:
            k += 1
        total = comb(N, k)*comb(N-k, k)
        print("互素分数", b, "H/N/k", H, N, k, "总数位长", total.bit_length(),
              "超过平方根", total*total > n)


def main():
    parser = ArgumentParser()
    parser.add_argument("--stop", type=int, default=512)
    parser.add_argument("--large", type=int, nargs="*", default=[65, 128, 512, 2048])
    args = parser.parse_args()
    small(args.stop)
    for n in [341, 561, 1105, 1729, 1093**2, 2**64+1, proth(33)[0]**2]:
        report(n, False, n, True)
    for bits in args.large:
        n, description = proth(bits)
        report(n, True, description, bits <= 65)


if __name__ == "__main__":
    main()
