"""对照 R0011 的标记、蒙哥马利五步与非单位拒绝。大幂通过因子上的精确余数判别。"""

import sys
from math import gcd, isqrt, prod

sys.path.insert(0, sys.argv[1])
from marked_order import compare, marked, profile


def input_words(name, n, d, e, old, factor):
    b = n.bit_length()
    data = profile(b)
    w = data["random_bits"]
    r = 1 << (16384 * data["limbs"])
    assert n % d == n % e == 0 and gcd(d, e) == 1 and e > 8190
    assert 1 < d and d*e <= 1 << w and n % 2 == 1
    # 求 raw ≡ 0 (d)，raw ≡ 2R (e)，raw ≡ 3 (8)。
    u = d * (2*r*pow(d, -1, e) % e)
    t = u + d*e*((3-u)*pow(d*e, -1, 8) % 8)
    raw = (8 << w) + (t-(8 << w)) % (8*d*e)
    z = raw//8 - (1 << w)
    assert marked(z, w) == raw
    for label, word in [("旧字", old), ("双因子字", z)]:
        x = marked(word, w)
        row = compare(n, x, r)
        g = row["decoded"]
        assert not row["guard_reject"] and g != (1 << w)+word
        assert row["result"] % n == pow(g, 13, n)*r % n
        print(name, b, w, data["limbs"], label, "字中1", word.bit_count(),
              "原底数改变", "前筛放行", "非单位", gcd(g, n) != 1)
        if label == "双因子字":
            assert g % d == 0 and g % e == 2
            # 不读取证书。首项按输入确定，两个非 2 选项用于对照。
            odd = (n-1) // ((n-1) & (1-n))
            p = next(j for j in range(3, 10000, 2) if odd % j == 0)
            assert all(p % i for i in range(2, isqrt(p)+1))
            for q, auth in [(2, True), (p, False), (p, True), (4, False)]:
                assert (n-1) % q == 0
                assert pow(g, (n-1)//q, d) == 0
                if q == 2:
                    print("  符号失败", q, "上限", 15*b*b//23, "写回下界", b*(b-2-b//3))
                elif not auth:
                    print("  认证失败", q)
                else:
                    assert pow(0, q, d) == 0
                    print("  回验失败", q)
        else:
            assert factor > 2 and n % factor == 0
            v = pow(g, (n-1)//2, factor)
            assert gcd(n, g) == 1 and v*v % factor != 1
            if (n-1) % 3 == 0:
                assert (n-1) % 81 == 0 and (n-1) % 243 != 0
                root = pow(g, (n-1)//6, factor)
                assert pow(root, 3, factor) == v
                assert 23*b*(b-4-b//3) > 15*b*b
                print("  三进赋值 4、六分之一幂和强条件差", root, (root**2+1-root) % factor)
            else:
                assert n % 3 == 2
            print("  因子、半幂和总幂余数", factor, v, v*v % factor, "可断定符号失败")


def main():
    s = 16385
    m = prod(p for p in range(2, 998) if all(p % i for i in range(2, isqrt(p)+1)))
    length = 206*(m//15)
    step = 225*length
    x = length*(16*pow(length, -1, 225) % 225) + step*((15 << s)//(16*step)+1)
    n = x**8//15
    y = (x-1)//15
    assert x == 15*y+1 and n.bit_length() == 131076
    fac = next(i for i in range(999, 200000, 2) if n % i == 0)
    input_words("八次幂", n, y, x+1, x**3 - (1 << (3*s-1)), fac)
    p = 9001
    n = ((1 << (15*p))-1)//32767
    assert all(p % i for i in range(2, isqrt(p)+1))
    input_words("奇间距", n, (1 << p)-1, ((1 << (2*p))+(1 << p)+1)//7, 0, 1512169)


if __name__ == "__main__":
    main()
