"""按降序首次越过阈值。整数区间运算向下截取覆盖常数。"""
from fractions import Fraction
from math import factorial

SCALE = 10**28


def weight(a, b):
    # 2 log(b/a) 的下界。正项余项按几何级数控制。
    r = Fraction(b-a, b+a)
    s = 4*sum(r**(2*i+1)/(2*i+1) for i in range(64))
    assert 4*r**129/(129*(1-r*r)) < Fraction(1, SCALE)
    return int(SCALE*s)


def lower(low, high, goal):
    # 表只保留未越界的多重集。最后一档内为相同权重，按重数阶乘除。
    row = {(0, 0): SCALE}
    total = {}
    for v in reversed(range(low, high)):
        w = weight(v, v+1)
        lam = Fraction(weight(v, high)+2, SCALE)
        factor = int(SCALE*max(0, 1-lam+lam**2/2-lam**3/6))
        new = row.copy()
        for (mass, k), value in row.items():
            r = 0
            while True:
                r += 1
                value = value*w//(SCALE*r)
                key = mass+r*v, k+r
                if key[0] >= goal:
                    # 前缀的实际指数和最多比取整后多每项一格。
                    assert goal-1+(k+r-1)+4*high < 500
                    total[k+r] = total.get(k+r, 0)+factor*value//SCALE
                    break
                new[key] = new.get(key, 0)+value
        row = new
    return sum(total.values()), total


if __name__ == "__main__":
    for l, h, g in [(25, 50, 252), (24, 49, 252), (21, 44, 252), (25, 54, 252),
                    (25, 50, 261), (25, 50, 275), (25, 48, 295), (25, 46, 301)]:
        value, rows = lower(l, h, g)
        print(l, h, g, value, value/SCALE, {k: round(v/SCALE, 10) for k, v in rows.items()})
