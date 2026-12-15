"""相邻互素模数。公开常量分解只涉及固定的辅助指数，不涉及 n±1。"""
from race_square import *
from flint import fmpz
from pathlib import Path
from sys import argv

def setup(h):
    assert h in (32,64)
    m=1<<h
    qs=[3,5,17,257,65537]+([641,6700417] if h==64 else [])
    assert prod(qs)==m-1
    assert all(all(x%i for i in range(2,isqrt(x)+1)) for x in qs)
    R=rr(h)
    while (u:=gcd(R,m-1))>1:R//=u
    return m,qs,R

def right(w,h,a):
    m,qs,R=setup(h)
    z=pow(a,2*R,w)
    d=gcd(w,pow(z,m-1,w)-1)
    d//=gcd(d,3)
    # 余下仍有非满阶交集时整次回退。
    for q in qs:
        if d==1:break
        if gcd(d,pow(z,(m-1)//q,d)-1)!=1:return 1
    return d

def example(h):
    m,qs,R=setup(h)
    p=next(m*i+1 for i in range(1,200000,2) if rr(h)%i==0 and
        fmpz(m*i+1).is_probable_prime() and extract(2*(m*i+1)+1,1,h,'pow',3,1)[0]>1)
    for j in range(1,200000,2):
        if R%j:continue
        q=2*j*(m-1)+1
        if not fmpz(q).is_probable_prime():continue
        for a in range(2,64):
            if right(q,h,a)>1:break
        else:continue
        break
    else:raise ValueError('右块无命中')
    print('generated',h,p,q,a,j,flush=True)
    v=(m**5//(1200*p*q))|1
    for i in range(2600000):
        t=v+2*i
        n=6*p*q*t+1
        if n%8!=3:continue
        # 不让其余两个大余因子轻易提供另一套公共模数。
        if not all(fmpz(x).is_probable_prime() for x in (t,n,(n+1)//4)):continue
        common=max(gcd(x+a0,y+b0) for x,y in ((p,q),(p,t),(q,t)) for a0,b0 in product((1,-1),repeat=2))
        if common>1024:continue
        print("postcondition",h,n.bit_length(),common,i,flush=True)
        Path(f'../checkpoints/shift{h}').write_text(str((n,a)))
        return
    raise ValueError('无样例')

def verify(n,h,a):
    if n<=3 or n%8!=3 or 64*n>(1<<h)**5 or not 2<=a<64:return False
    m,qs,R=setup(h)
    x=extract(n,1,h,'pow',3,1)[0]
    y=right((n-1)//2,h,a)
    if min(x,y)<=1 or (n-1)%(x*y):return False
    d,c=search(n,m,2,True)
    if d:return False
    Z=pow(2,(n-1)//(x*y),n)
    if not check(n,1,[x,y],Z):return False
    print("verified",h,n.bit_length(),x.bit_length(),y.bit_length(),c)
    return True

if __name__=="__main__":
    from ast import literal_eval
    for hs in argv[2:]:
        h=int(hs)
        if argv[1]=="find":example(h)
        else:
            n,a=literal_eval(Path(f'../checkpoints/shift{h}').read_text())
            assert verify(n,h,a)
