"""按剩余层数和乘积数从根出发，独立复核奇偶容量。"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from lucas_braid_chain import cap


@lru_cache(None)
def upper(o,e,d,left):
    if d==0:
        return o
    if left<d:
        return 0
    a=2*max(o,e)
    answer=0
    for num in range(1,left-d+2):
        for even in (0,1):
            odd=num-even
            # 逐个补入奇下标，容许同一层用刚补入的差。
            x=o
            for _ in range(odd):
                x=max(x,o+min(e,o+x))
            y=a if even else e
            h=gcd(x,y)
            if max(x,y)<<(d-1)>answer:
                answer=max(answer,h*upper(x//h,y//h,d-1,left-num))
        if 2*(num-1)*o>=e:
            break
    return answer


def constants():
    r,s,b=F(7,4),F(16,7),F(64,49)
    assert r*r*s==7 and r*b==s and 2**7<=r**9
    assert F(9,5)**7<=F(8,5)**9
    for g in (1,2):
        c=r if g==1 else s
        f=F(8,7) if g==1 else r
        assert (3/r)**9*(F(g,3))**7<=c**9
        assert (5*f/r)**9<=2**7*(c*b)**9
        assert F(7,5)**9 < F(3,2)**7*b**9
        assert ((5/F(2))**9)*F(2,5)**7<=5**2
        assert F(5)**2<= (c*b)**9
        assert F(7,5)**2 < b**9


if __name__=="__main__":
    constants()
    for d,budget in [(6,7),(9,11),(12,15),(15,19),(17,26)]:
        x=upper(1,0,d,budget)
        assert x==cap(d,budget)
        print(d,budget,x,upper.cache_info(),flush=True)
    assert x==104625
