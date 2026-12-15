"""独立的局部符号表、整数分解复验及各筛的条件覆盖。"""
from math import gcd,isqrt
from fractions import Fraction
from flint import fmpz
from pathlib import Path
from functools import lru_cache

LS=(7,13,19,31,37,43,61,67,73,79,97)

def setup(t):
    h=3*t*t
    return h,h**4-h*h+1,t*(h**3-2*h)

@lru_cache(None)
def pair(l):
    a,b=next((a,b) for b in range(1,2*isqrt(l)+2) for a in range(-2*isqrt(l),2*isqrt(l)+1)
             if a*a-a*b+b*b==l)
    return ((a,b),(a-b,-b))

def digit(t,l,a,b,c):
    r=-a*pow(b,-1,l)%l
    assert (r*r+r+1)%l==0 and (a*a-a*b+b*b)==l
    x=pow(1+9*r*r*t**4,(l-1)//c,l)
    if not x:return None
    return next(i for i in range(c) if pow(-r,i*(6//c),l)==x)

@lru_cache(None)
def primes(n):
    ps=[(int(q),e) for q,e in fmpz(n).factor()]
    m=1
    for q,e in ps:
        assert fmpz(q).is_prime() and q%24==1
        m*=q**e
    assert n==m
    return ps

def check(t,g,c):
    H,n,T=setup(t)
    assert gcd(g,n)==1
    j=0
    for q,e in primes(n):
        x=pow(g,(q-1)//c,q)
        j+=e*next(i for i in range(c) if pow(T,24//c*i,q)==x)
    return j%c

def tables():
    for c in (6,3):
        lost=Fraction(1)
        with Path(f'checkpoints/local-{c}').open('w') as f:
            for l in LS:
                cnt=[0]*5
                for i in range(l):
                    t=next(t for t in range(1,2*l+1) if t%l==i and t%2==c%2)
                    H,n,T=setup(t)
                    v=[digit(t,l,a,b,c) for a,b in pair(l)]
                    print(l,i,*v,file=f)
                    if n%l==0:
                        assert None in v
                        cnt[0]+=1
                        continue
                    assert v==[check(t,a-b*H**2,c) for a,b in pair(l)]
                    g,h=[gcd(j,c)==1 for j in v]
                    cnt[1]+=g
                    cnt[2]+=h
                    cnt[3]+=g*h
                    cnt[4]+=g or h
                gain=lost*Fraction(cnt[4],l)
                print(c,l,pair(l)[0],cnt,'新增',gain,'与旧重叠',Fraction(cnt[4],l)-gain)
                lost-=gain
            print('未选',lost)
    for u in range(7):
        a,b,w=((-2,1,0),(-3,-1,-1),(-2,1,-1),(-2,1,1))[min(u,7-u)]
        row=[]
        for t in range(2,225,2):
            if t%7!=u:continue
            H,n,T=setup(t)
            assert check(t,a-b*H**2,6)==w%6
            row.append((t%32,check(t,a-b*H**2,24)))
        print('七',u,[y for x,y in sorted(row)])
    for t in range(1,803):
        H,n,T=setup(t)
        if t%5:assert check(t,5,3)==1
        if t%7:
            a,b,w=((-3,-1,-1),(-2,1,-1),(-2,1,1))[min(t%7,7-t%7)-1]
            assert check(t,a-b*H**2,3)==w%3
        if t%2:
            ds=[1]
            for q,e in primes(n):
                ds=[x*q**j for x in ds for j in range(e+1)]
            assert not any(x%H==1 and 1<x<n for x in ds)
            assert all(pow(T,12,q)==q-1 and pow(T,8,q)!=1 for q,e in primes(n))
    print('方向与五七',802)

if __name__=='__main__':tables()
