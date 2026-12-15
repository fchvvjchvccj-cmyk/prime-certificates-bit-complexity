"""入口只接收 t。两个证书各自固定宽度，无需公开因子表。"""
from math import gcd,isqrt
from pathlib import Path

H=1<<129
def split(C,u,v):
    D=4*u*v*C+(u-v)**2
    s=isqrt(D)
    d,m=divmod(s-u-v,2*u*v)
    if s*s!=D or d<=0 or m:
        return None
    p,q=1+u*d,1+v*d
    return (p,q) if p*q==C else None

def short(p,z):
    K,rem=divmod(p-1,H)
    if rem or not 1<=K<H*(H-1) or not 0<=z<p:
        return False
    m,s=divmod(K,H)
    d=s*s-4*m
    if d>=0:
        y=isqrt(d)
        if y*y==d and (s-y)%2==0 and s>y and (1+H*((s-y)//2))*(1+H*((s+y)//2))==p:
            return False
    return pow(z,H//2,p)==p-1

def recover(t):
    C=4*t+1
    R=split(C,1,4)
    if not R:
        return None
    p,q=R
    assert q==4*p-3 and 6*p*q+1==24*t+7
    return p,q

def verify(t,z,w,half=False):
    pair=recover(t)
    if not pair:
        return False
    p,q=pair
    n=24*t+7
    a=n-1 if half else 1
    return p>=8 and short(p,z) and 0<=w<n and w!=a and pow(w,p,n)==a

def cost(k):
    return k.bit_length()+k.bit_count()-2

def main():
    t=int(Path('../work33/checkpoints/mix').read_text())
    p,q=recover(t)
    n=24*t+7
    K=(p-1)//H
    z=pow(5,K,p)
    w=pow(3,6*q,n)
    a=pow(3,3*q,n)
    assert w==a*a%n and verify(t,z,w) and verify(t,z,a,True)
    assert p%5==3 and not verify(t,0,w) and not verify(t,z,1)
    assert not verify(t,z,n-1,True) and not verify(t,z,n+w)
    # 末次比较才失败的规范字段。
    assert not verify(t,z,2) and pow(2,p,n)!=1
    print('尺寸',*[r.bit_length() for r in [n,p,q,K,6*q,3*q]],'二部',(p-1&-(p-1)).bit_length()-1)
    print('短商',K<H*(H-1),'判别式负', (K%H)**2<4*(K//H),'证书',p.bit_length()+n.bit_length())
    print('次数',K.bit_length()-1, (6*q).bit_length()-1,(3*q).bit_length()-1,128,cost(p))
    print('直接固定底自验',((p-1)//2).bit_length()-1,((n-1)//2).bit_length()-1,(3*q).bit_length()-1)
    for tag in ['main','badmain']:
        print('形状筛',tag,recover(int(Path('../work33/checkpoints',tag).read_text())) is not None)
if __name__=='__main__':
    main()
