"""修复失败的 Euler 投影，并独立检查重数、成功比例与特殊固定底数。"""
from race_thirteen import *
from race_clasp import auxiliary,quadratic
from math import lcm
from fractions import Fraction

def repair(c,h):
    # 小规模对照通过试除取得因子，单独付费。
    z=0
    for r,t in factors(c):
        if (r-1)%h:return None
        m=r**t
        a=next(a for a in range(2,r) if pow(a,(r-1)//2,r)==r-1)
        y=pow(a,(r-1)//h*r**(t-1),m)
        assert pow(y,h//2,m)==m-1
        z+=y*(c//m)*pow(c//m,-1,m)
    return z%c

def mass(c):
    tot=1
    for r,t in factors(c):
        v=(c-1)//2
        phi=(r-1)*r**(t-1)
        g=gcd(phi,v)
        tot*=g if phi//2%g==0 else 0
    return Fraction(tot,c)
for c,h in ((25,8),(17**2,16),(5**2,4),(5*13,4),(583045,4)):
    z=repair(c,h)
    if z is not None:assert pow(z,h//2,c)==c-1
    assert mass(c)==Fraction(sum(pow(a,(c-1)//2,c)==c-1 for a in range(c)),c)
    print("repair",c,h,z,mass(c))
for n in (1452193,1166089,1861,4513,6073):
    P,C,H=params(n)
    Q=n**6-1
    d=actual(n)
    print("control",n,I(n).is_prime(),n%5,P,C,H,[project(c,h,a)[1] for a,h,c in zip((13,13,5),H,C)],d,[d//gcd(d,Q//c) for c in C])
for n in range(145,400000000,156):
    c=(n+1)//2
    if pow(13,(c-1)//2,c)==c-1 and not I(c).is_prime():
        print("fixed",n,n%5,I(n).is_prime(),c,factors(c),maincheck(n),mass(c))
        if I(n).is_prime():break
else:print("no fixed success with prime input in interval")
