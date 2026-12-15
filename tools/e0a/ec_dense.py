"""两个二进制移位卷积，混合二三基，回代和转置。"""
from math import gcd
from random import Random

def run(k,P,Q,w,rng):
    p=4*k
    n=2*p-1
    R=1<<w
    A,B,C=([rng.randrange(-R,R) for _ in range(p)] for j in range(3))
    a=[-P*i%k for i in range(n)]
    b=[-Q*i%k for i in range(n)]
    s=(12*p*R*R).bit_length()+1
    while gcd(s,k)!=1:s+=1
    M=2**s-1
    inv=pow(k,-1,s)
    width=3*s
    def fold(v):
        z=v+[0]
        return [z[i]-z[i+p]-z[i+6*k] for i in range(2*k)]+[z[i]+z[i+2*k] for i in range(2*k,p)]
    def channel(e):
        t=[((r+e*h)*inv)%s for r,h in zip(a,b)]
        def pack(v):
            return sum(((x<<j)%M)<<(width*i) for i,(x,j) in enumerate(zip(v,t)))
        v=pack(A)*pack(B)
        def read(i):
            return ((v>>(i*width))%2**width<<(-t[i]%s))%M
        c=[read(i) for i in range(n)]
        # 折回矩阵的转置，再乘逆扭，和反序的带扭列作普通卷积
        d=C+[-C[i]+C[i+2*k] for i in range(2*k)]+[-C[i] for i in range(2*k-1)]
        u=sum(((x<<(-t[i]%s))%M)<<(width*i) for i,x in enumerate(d))
        V=u*sum(((x<<t[i])%M)<<(width*(p-1-i)) for i,x in enumerate(B))
        T=[((V>>((p-1+i)*width))%2**width<<t[i])%M for i in range(p)]
        assert sum(x*y for x,y in zip(T,A))%M==sum(x*y for x,y in zip(fold(c),C))%M
        return c
    c,d=channel(1),channel(0)
    out=[(2*x-y+M//2)%M-M//2 for x,y in zip(c,d)]
    H=2**P*3**Q
    N=H**4-H*H+1
    W=[2**((P*i+k-1)//k)*3**((Q*i+k-1)//k) for i in range(n)]
    def val(v):return sum(x*y for x,y in zip(v,W))%N
    assert val(fold(out))==val(A)*val(B)%N
    ref=[0]*n
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            ref[i+j]+=x*y*(2**((a[i]+a[j]-a[i+j])//k)*3**((b[i]+b[j]-b[i+j])//k))
    assert ref==out
    return s

if __name__=='__main__':
    rng=Random(20261215)
    for k in (1,2,3,11,22,23,32,69,121,253,506):
        for P,Q in ((834,1),(58,73),(128,47)):
            print(k,P,Q,run(k,P,Q,12,rng))
