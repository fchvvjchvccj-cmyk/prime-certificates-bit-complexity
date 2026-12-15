"""定向检查、互反表、退化输入、真固定起点和七部。"""
from ec_gate import Mod,setup,raw,pair
from ec_grid import sqroots,norm
from sp_split import check
from flint import fmpz
from collections import Counter
from math import gcd

def mixed(m,r):
    t=2**m*3**r
    h,n,_=setup(t)
    n2,n3=2**(4*m),3**(4*r+2)
    g=Mod(n)
    if n2>n3:
        p=(-8,1) if h*h%7==1 else (1,125)
        for _ in range(4+8*r):p=g.lam(p)
        ok=g.test(p,4*m,0)
    else:
        p=(15,1) if not m else ((-7,4) if h*h%7==2 else ((-2-3*h*h)**2-9,9))
        for _ in range(4*m):p=g.dbl(p)
        ok=g.test(p,0,4*r+2)
    assert ok==bool(fmpz(n).is_prime()),(t,m,r)
    return ok

def char():
    for t in (2,4,8,10,20,40,1,3,9):
        h,n,_=setup(t)
        e=h*h%7
        if t%2:
            assert check(t,15,3)==1 and check(t,3,3)==0
            continue
        y,d=(-1+2*h*h,2) if e==2 else (-2-3*h*h,3)
        print('互反',t,e,check(t,y+d,3),check(t,y-d,3))
        assert {check(t,y+d,3),check(t,y-d,3)}=={1,2} and not check(t,d,3)
    out=Counter()
    for m in range(17):
        for r in range(10):
            out[mixed(m,r)]+=1
    print('混合',out)

def seven(x):
    return x**6+564*x**5-5808*x**4-123136*x**3-189696*x*x-49152*x+4096

def bad(x):return 7*x*x-4*x+16

def regress():
    assert not list(sqroots((-1,0))) and norm((-1,0))==1
    n=73
    ok=[x for x in range(n) if raw((x,1),0,2,n)]
    assert len(ok)==9 and all(pow(x,24,n)!=1 for x in ok)
    print('非基域',ok)
    assert not raw((8,1),1,1,n) and sum(raw((i,1),1,1,setup(2)[1]) for i in range(setup(2)[1]))==3
    k=73**2
    x=next(i for i in range(73) if (i*i+20*i-8)%73==0 and (i*i+20*i-8)%k)
    assert raw((x,1),2,0,k)
    print('重数',k,x,(x*x+20*x-8)%k)
    h,n,_=setup(82)
    assert n%k==0
    u=72
    a,b=Mod(n).dbl((u,1))
    assert gcd(b,n)==k and not raw((u,1),2,0,n)
    print('极点',u,gcd(b,n))
    for t in [4,10,94,5680]:
        h,n,_=setup(t)
        v,a,c=pair(t)
        if (h*h-1)%7:continue
        good=set();wrong=set()
        for u in range(2,1500):
            p=general(u,n,(h*h-1)//7)
            if p is None:continue
            if not seven(p)%n:good.add(p)
            if not bad(p)%n:wrong.add(p)
            if len(good)==6 and len(wrong)==2:break
        assert len(good)==6 and len(wrong)==2
        assert all((p*(p-8)**3-64*p*(p+1)**3)%n==0 for p in wrong)
        assert all((p*(p-8)**3-64*p*(p+1)**3)%n for p in good)
        print('七部',t,len(good),len(wrong),min(good),min(wrong))
    print('符号表')
    for p in [7,13]:
        for i in range(p):
            n=setup(i)[1]
            print(i,n%p,int(fmpz(n).jacobi(p)),end=';')
        print()

def general(u,n,k):
    return Mod(n).proj(u,1,scalar=k)

if __name__=='__main__':
    char()
    regress()
