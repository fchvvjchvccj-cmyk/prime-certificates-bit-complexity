"""第四十轮。只使用有理上界核验连续区间，固定参数均向不利方向取整。"""
from fractions import Fraction as F
from math import factorial


def log_upper(x):
    if x <= 1:
        return F(0)
    z = (x-1)/(x+1)
    return 2*(z+z**3/3+z**5/(5*(1-z*z)))


def check():
    g, c = F("0.2844"), F("0.376")
    assert sum(F(1, factorial(i)) for i in range(15))*(32*g)**2 > 225
    # 题给粗二次式在非负实轴的顶点。
    A, B, C, D = c-F("1.248")*g, F(".248"), 1/(4*g*g), 1/(2*g**3)
    x = max(0, (A*D-B*C)/(2*B*D))
    peak = 8*F("1.74")*(A-B*x)*(C+D*x)
    print("粗式", x, peak, float(peak))
    assert peak < F(".91")
    assert 4096*(F(".6249")/F(".6245")-1) > 2
    assert F(".6245")/4096 + F(".0001")*F(".373")/F(".6245") < F(".00023")
    theta = F(7,32)
    for v in map(F, (".49", ".519", ".620")):
        s = max(F(".520"), v+F(".001"))
        n, l, m = s*F(".4"), s*F(".6"), 1-s
        # 取不超过目标的整数个标签，指数端点向下误差各不超过 .00023。
        e = F(".00023")
        gap = [n-e, F(2,3)-s, m-l, v-(m+2*e), s-2*e-v,
               1+v-2*n-3*l, 2-2*theta+(2+theta)*v-(7-4*theta)*n-(4-theta)*l]
        print("分布余量", v, min(gap), gap)
        assert min(gap) >= F(".0005")
    eta = F(".00001")
    # 中间段对所有 g 统一，向下取 .274 会同时放大两类损失。
    for g in [F(".278"), F(".274")]:
        # a 在 [g,.42]，t 随 a 递增，u 随 a 递减。
        best = -1
        for i in range(int(g*10000), 4200):
            a, b = F(i,10000), F(i+1,10000)
            t, u = (a+g)/(1+2*a), g/(1+2*b)
            first = 2/F(".620")*log_upper(c/t)+8*eta/t**2
            second = 4*max(0, c-t)*log_upper(b/g)/u**2
            if first+second > best:
                best, spot = first+second, a
        print("中间段", g, spot, float(best))
        assert best < F(".9")
    small = 2/F(".620")*log_upper(c/F(".278"))+8*eta/F(".278")**2
    print("首类", float(small))
    assert small < F(".98")
    # e^(-5/16) 的交错级数给极限指数两侧界。
    lo = sum((-F(5,16))**i/factorial(i) for i in range(14))*F(3,8)
    hi = lo + F(3,8)*F(5,16)**14/factorial(14)
    print("极限", float(lo), float(hi), float(3+hi/2))
    assert F(".274") < lo <= hi < F(".2744")


if __name__ == "__main__":
    check()
