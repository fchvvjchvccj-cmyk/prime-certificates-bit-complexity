"""固定公开形状的等宽路线计数。把外部标签的真实性与模幂分开。"""
from shift_check import setup,factors
from math import prod,gcd,isqrt
from sq_tags import repair
from collections import Counter
def trace(t,k,z,mode):
    H,n,T=setup(t)
    p=sorted(set(factors(k))-{2,3})
    b=n.bit_length()
    S=Counter()
    def power(x,e):
        assert e>0
        S['平方']+=e.bit_length()-1
        S['乘']+=e.bit_count()-1
        return pow(x,e,n)
    def rw(x,ls):
        if len(ls)==1:
            return {ls[0]:x},1
        i=len(ls)//2
        if mode=='位长':
            i=min(range(1,len(ls)),key=lambda j:abs(prod(ls[:j])-prod(ls[j:])))
        l,r=ls[:i],ls[i:]
        a,h=rw(power(x,prod(r)),l)
        d,u=rw(power(x,prod(l)),r)
        return a|d,max(1+h,u)
    def verify(X,W):
        if not p or mode=='逐项':
            assert power(X,k//24)==W
            ds=[power(X,k//l)-1 for l in p]
            hold=1
        else:
            y,hold=rw(power(X,k//(24*prod(p))),p)
            l=min(p,key=lambda a:a.bit_length()+a.bit_count())
            assert power(y[l],l)==W
            ds=[v-pow(W,j%24,n) for j,v in y.items()]
        S['乘']+=max(len(ds)-1,0)
        return prod(ds)%n!=0,hold
    W=pow(T,[0,7,13,1,19][t%5],n)
    X=power(5*z**24%n,(n-1)//k)
    gen=S.copy()
    S.clear()
    ok,h=verify(X,W)
    return ok,gen,S,h

def run(t,u):
    H,n,T=setup(t)
    v=t//u
    for k in (H,2*H,9*u**4):
        for mode in ('逐项','平衡','位长'):
            for z in range(1,8):
                ok,g,s,h=trace(t,k,z,mode)
                if ok:break
            assert ok
            print(t,k,mode,z,tuple(g.values()),tuple(s.values()),h,'生成含自验/独验',sum(g.values())+sum(s.values()),sum(s.values()))
    print('枚举',min((isqrt(n)-1)//(9*u**4),(v**8+v**4)//(9*u**4)))
def dynamic(t,z):
    H,n,T=setup(t)
    hist,s,X=repair(t,H,z)
    P=Counter(factors(H))
    prior=set(P)
    gen=cnt=0
    for R,nxt,sq,mul in hist:
        ds=sum((H//p).bit_length()+(H//p).bit_count()-2 for p in prior)
        gen+=sq+mul+ds
        cnt+=ds
        prior=set(nxt)
    assert not prior
    a=H//24
    gen+=a.bit_length()+a.bit_count()-2+s.bit_length()+s.bit_count()-2
    print('动态',t,z,len(hist),'检测',cnt,'含定向',gen,'正向',s)
    assert pow(X,a,n)==T
if __name__=='__main__':
    run(44,4)
    run(1736,56)
    for t,z in [(60,17),(240,6),(1500,6),(1540,37)]:dynamic(t,z)
    H,n,T=setup(240)
    a=9*48**4
    assert a>5**8+5**4 and pow(pow(7,(n-1)//a,n),a//24,n)==pow(T,7,n)
    print('七的免终检',H,n,a,pow(7,(n-1)//a,n))
