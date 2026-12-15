"""独立七部投影和两个素理想同时核对。不用七部认证本轮主例。"""
from ec_seed import general,seven,bad
from ec_gate import setup,Mod,raw
from math import gcd
from pathlib import Path

def f7(x,n):
    a=x*x+20*x-8
    r=27*x*(x+4)**3
    f=32*(x+1)**2*a-r
    d=(bad(x)*seven(x))**2
    assert d==(r*f-128*(x+1)**2*a**3)**2
    b=f-4*a*a
    h=d-24*(x+1)*(x+4)*a*b*(r*b-f*f)
    return x*pow(h,3,n)%n,pow(d,3,n)

def verify(t):
    h,n,_=setup(t)
    L=49
    assert not (h*h-1)%L
    for u in range(2,500):
        x=general(u,n,(h*h-1)//L)
        if x is None:continue
        v,w=f7(x,n)
        if gcd(w,n)!=1:continue
        y=v*pow(w,-1,n)%n
        assert y==general(u,n,(h*h-1)//7)
        if not seven(y)%n:
            print(t,u,x,y)
            return
    raise ValueError(t)

def count():
    for t in (1,2):
        h,n,_=setup(t)
        a,c=(0,2) if t==1 else (4,2)
        num=sum(raw((x,1),a,c,n) for x in range(n))
        assert num==h**4//(12 if a else 9)
        print('全域',t,num,n)
        if a:
            assert sum(raw((x,1),4,0,n) for x in range(n))==32
            assert sum(raw((x,1),0,2,n) for x in range(n))==9

if __name__=='__main__':
    count()
    for t in (4,94,5680):verify(t)
