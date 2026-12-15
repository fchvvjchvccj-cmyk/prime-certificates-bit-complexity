"""半素数支路。接收 n 与 P，恢复后只对一个辅助因子判素。"""
from pathlib import Path
from flint import fmpz
from math import isqrt
from fold_mix import split,cost
P=2**64

def choose():
    path=Path('checkpoints/seven')
    if path.exists():
        return int(path.read_text())
    for i in range(3000000):
        d=P**2//8+1+2*i
        p,q=1+P*d,1+2*P*d
        n=1+P*p*q
        if all(fmpz(z).is_probable_prime() for z in (p,q,n)):
            path.write_text(str(n))
            return n
    raise RuntimeError

def start(n):
    C,v=divmod(n-1,P)
    if v or C<2:
        raise ValueError
    p,q=split(C,1,2)
    assert 8<=p<q and (P*p+1)**2>n and (p-1)%P==0
    return p,q

def small(p,z):
    K,v=divmod(p-1,P)
    if v or not 1<=K<P*(P-1) or not 0<=z<p:
        return False
    b,s=divmod(K,P)
    a=s*s-4*b
    if a>=0:
        h=isqrt(a)
        if h*h==a and (s-h)%2==0 and s>h:
            return False
    return pow(z,P//2,p)==p-1

def check(n,z,x):
    p,q=start(n)
    return small(p,z) and 0<=x<n and pow(x,P,n)!=1 and pow(x,P//2*p,n)==n-1

def cert(n):
    p,q=start(n)
    a,z=next((a,pow(a,(p-1)//P,p)) for a in range(2,128) if pow(a,(p-1)//2,p)==p-1)
    b,x=next((b,pow(b,q,n)) for b in range(2,128) if pow(b,(n-1)//2,n)==n-1 and pow(b,q*P,n)!=1)
    assert check(n,z,x) and not check(n,z,1) and not check(n,1,x)
    assert P**7>n and P**13<n**2 and (p-1)//P%2
    # 只为独立质量旁证确认第二个素因子，不进入原验证器。
    y=next(pow(a,(q-1)//P,q) for a in range(2,128) if pow(a,(q-1)//2,q)==q-1)
    assert small(q,y)
    print('无格',n.bit_length(),p.bit_length(),q.bit_length(),((p-1)//P-P**2//8-1)//2,a,b)
    print('投影与验算', ((p-1)//P).bit_length()-1,q.bit_length()-1,63,64+cost(p))
if __name__=='__main__':
    cert(choose())
