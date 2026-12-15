"""只求首次跨过模数之前的一个二项式向量，按实际系数计宽。
这里复用二项递推作为独立对照，不把 Python 算术视作双栈一步。
"""
from math import comb, isqrt

from experiment import require
from reached import cm
from single import first, first_prime, limit, proth, shifts


def inspect(p: int, r: int, ends: int, factor: int, detail: str):
    b = p.bit_length()
    e, j = ends, 0
    while e >= r:
        e //= 2
        j += 1
    require(e < r <= 2*e+1 and e < p and j, "未找到有效指数前缀")
    require(0 < factor < p, "缩放因子范围")
    z = factor
    span = e//2 + 1
    written = half = unsigned = large = 0
    check_sum = 0
    for i in range(span):
        if i < 25 or (e <= 500000 and i in (e//4, e//2)):
            require(z == comb(e, i)*factor % p, "中间行系数与独立二项式不符")
        require(z, "系数不应为零")
        times = 1 if 2*i == e else 2
        mag = min(p-z, z).bit_length()
        unsigned += times*z.bit_length()
        written += times*mag
        half += mag
        large += times*(mag > 1850)
        check_sum = (check_sum + times*z) % p
        z = z*(e-i)*pow(i+1, -1, p) % p
    require(check_sum == factor*pow(2, e, p) % p, "行和校验失败")
    lower = 3700*(e//200)
    if b >= 2048:
        require(lower <= written and lower > cm(b, 1)+b, "分块下界不足")
    print(detail, "b/r/前缀/移位", b, r, e, j, "无符号/有符号/半行/超1850位",
          unsigned, written, half, large, "分块界", lower, "V", cm(b, 0))


def main():
    for b in [65, 128, 512, 2048]:
        p, data = proth(b)
        r, order, last, total = first_prime(p, limit(b))
        old, old_cost = first(p, b)
        grid, grid_cost = first(p, isqrt(limit(b))+1)
        print("参数", data, "旧模/试除/行/共享选模乘", old, old-1, b*isqrt(old)-1, old_cost,
              "改进模/行/共享选模乘", grid, shifts(b, grid), grid_cost,
              "素模/阶/行/末轮/累计", r, order, shifts(b, r), last, total)
        inspect(p, r, p-1, 1, "第一行")
        inspect(p, r, p-1, pow(2, b+2, p), "乘二幂")
        inspect(p, old, p, 1, "旧模的正平移对照（有符号位长相同）")


if __name__ == "__main__":
    main()
