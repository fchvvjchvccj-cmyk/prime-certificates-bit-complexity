"""复核选档、概率质量、边界和计时常数。仅在云端运行。"""
from fractions import Fraction as F
from collections import Counter
from math import ceil

K = 16384
M = 4096
delta = F(243, M)
h = [M]
for _ in range(16):
    h.append(max(0, h[-1] - 405 + ceil(delta * h[-1])))
assert h[-1] == 0 and h[6] == 2972
choices = [next(j for j, v in enumerate(h) if v <= i) for i in range(M)]
bins = Counter(choices)
assert all(bins[j] == h[j-1] - h[j] > 0 for j in range(1, 17))
print("生存人数", h)
print("各档人数", [bins[j] for j in range(1, 17)])


def charge(x):
    return sum(v * (min(x, j*delta) + int(j*delta <= x)) for j, v in bins.items()) / M


ratios = []
for j in range(1, 17):
    x = j * delta
    assert charge(x) - charge(x-delta) <= 5*delta/3
    for t in (x-F(1,M**2), x, x+F(1,M**2)):
        assert charge(t) <= 5*t/3
    ratios.append(charge(x)/x)
print("原表最大倍率", max(ratios), float(max(ratios)))


def best(m, den, d):
    # 取各节点累积约束允许的最小整数生存人数。
    def schedule(a):
        s = [den]
        for j in range(1, m+1):
            s.append(max(0, ceil(den + d*(sum(s)-den*j*a))))
        assert all(v >= w for v, w in zip(s, s[1:]))
        return s
    lo = F(1)
    hi = F(3)
    for _ in range(55):
        mid = (lo+hi)/2
        if schedule(mid)[-1] == 0:
            hi = mid
        else:
            lo = mid
    s = schedule(hi)
    factor = max((den-s[j]+d*sum(s[:j]))/(den*d*j) for j in range(1,m+1))
    # 严格不等式需要的最小整数比下界的向下取整多一。
    strict = [den]
    for j in range(1, m+1):
        strict.append(max(0, 1+(den + d*(sum(strict)-den*j*factor)).__floor__()))
    assert strict[-1] > 0 and s[-1] == 0
    opt = 1/(1-(1+d)**(-m))
    assert opt <= factor <= opt+1/(den*d)
    print("档数、字数、连续概率最优、量化最优、费用门槛",m,den,float(opt),float(factor),float(2/(3*factor)))
    if m == 16:
        print("量化最优精确比",factor,"生存人数",s)


best(16, M, delta)
best(303, 2**20, F(54, K))
for b in (2**21,2**21+K-2,2**21+K-1,2**22,2**25-2,2**40):
    n = (b+K+1)//K
    w = (9*K+3)*n+1
    D = 4*w*18*n
    B = F(2*b*b,3)
    extra = b+1+(w-1)+25
    assert D/B >= delta and 20*(16*D) <= 13*b*b
    assert extra*64 <= b*b and extra+16*D < B
    for j in bins:
        s = min(362,53*j)
        assert 3*b+3*(3*K+2)*n+31+s*(n*(196616*n+4)+2) <= extra+j*D
    print("位长、列、D、最大往返、公共费用",b,n,D,16*D,extra)


def clock(n, j, halt, yes):
    # 逐列移除标记，模拟真实截止点上先判结果的次序。
    marks = [True]*n
    left = 0
    for k in range(1, 18*j*n+1):
        take = not left
        left = 18*j-1 if take else left-1
        more = False
        for idx, bit in enumerate(marks):
            if take and bit:
                marks[idx] = take = False
            more |= marks[idx]
        assert left + 18*j*sum(marks) == 18*j*n-k
        if k == halt:
            return k,yes
        if not more and left == 0:
            return k,False
    raise AssertionError


for n in (1,2,5,8):
    for j in bins:
        cap = 18*j*n
        for halt in (1,cap-1,cap,cap+1,cap*2):
            for bit in (False,True):
                assert clock(n,j,halt,bit) == (min(halt,cap),bit and halt<=cap)
print("时钟边界复核通过")
