"""全枚举小模数，交叉核验概率、重复因子损失、固定底数和盲恢复。"""
from math import gcd,prod,isqrt
from fractions import Fraction
from pathlib import Path
from fold_mix import split,recover,H,short
from fold_grid import P,lo,step

def fac(n):
    a={}
    for p in range(3,isqrt(n)+1,2):
        while n%p==0:
            a[p]=a.get(p,0)+1
            n//=p
    if n!=1:
        a[n]=a.get(n,0)+1
    return a

def formula(c,f):
    h=(c-1)&-(c-1)
    t=(c-1)//h
    den=1
    for p,a in f.items():
        y,b=divmod(p-1,h)
        if b:
            return Fraction(0)
        den*=2*(y//gcd(t,y))*p**(a-1)
    return Fraction(1,den)

def tests():
    cases={}
    for c in range(3,2002,2):
        f=fac(c)
        phi=prod((p-1)*p**(a-1) for p,a in f.items())
        count=sum(pow(x,(c-1)//2,c)==c-1 for x in range(c))
        rho=formula(c,f)
        assert rho*phi==count
        if not rho:
            continue
        if len(f)==2 and sum(f.values())==2:
            p,q=f
            g=gcd(p-1,q-1)
            u,v=(p-1)//g,(q-1)//g
            assert rho==Fraction(1,4*u*v) and (u+v)%2
            assert split(c,u,v)==(p,q)
        key=(len(f),max(f.values()))
        cases.setdefault(key,(c,str(rho)))
    print('逐单位核验',cases)
    t=int(Path('../work33/checkpoints/mix').read_text())
    p,q=recover(t)
    for a in range(2,64):
        z=pow(a,(q-1)//H,q)
        if short(q,z):
            print('独立确认另一个因子',a)
            break
    else:
        raise AssertionError
    C=4*t+1
    assert formula(C,{p:1,q:1})==Fraction(1,16)
    assert pow(5,(C-1)//2,C)==C-1
    print('合成实例',formula(C,{p:1,q:1}),'位字分母指数',C.bit_length())
    for tag in ['badmain','main','mix']:
        n=24*int(Path('../work33/checkpoints',tag).read_text())+7
        print(tag,n%25,n%121,n%16)
    for i in (819,1606,24517):
        t=lo+step*i
        n=1+P*(1+P*t)
        print(i,n%25,n%121,n%16)
    for b in (150827,149197):
        print(b,(pow(2,b,25)-1)%25,(pow(2,b,121)-1)%121,15)
    for b in (771,910,150827,149197):
        k=16384
        N=(b+1)//k+1
        tau=4*((9*k+3)*N+1)
        print('时钟',b,2*b+2,2*b+3,N,tau,288*N,288*N//(N+1))
if __name__=='__main__':
    tests()
