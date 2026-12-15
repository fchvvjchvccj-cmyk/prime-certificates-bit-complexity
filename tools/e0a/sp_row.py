"""整环扭转与有符号装箱。独立比对精确定点和逐项公式。"""
from math import gcd
from random import Random
from flint import fmpz

def check(k,m,r,w,rng):
    p=4*k
    n=2*p-1
    R=2**w
    A=[rng.randrange(-R,R) for _ in range(p)]
    B=[rng.randrange(-R,R) for _ in range(p)]
    P=2*m
    Q=2*r+1
    a=[-P*i%k for i in range(n)]
    b=[-Q*i%k for i in range(n)]
    z=[2**u*3**v for u,v in zip(a,b)]
    def exact(s):
        return sum(A[i]*B[s-i]*(z[i]*z[s-i]//z[s] in (1,2**k,3**k,6**k) and
            2**((a[i]+a[s-i]-a[s])//k)*3**((b[i]+b[s-i]-b[s])//k)) for i in range(max(0,s+1-p),min(p,s+1)))
    C=[exact(s) for s in range(n)]
    S=1<<(1024*p*R*R).bit_length()
    F=[int(fmpz(t*S**k).root(k)) for t in z]
    def conv(U,V):
        ret=[0]*n
        for i,x in enumerate(U):
            for j,y in enumerate(V):
                ret[i+j]+=x*y
        return ret
    def mul(T):
        return [x*y for x,y in zip(T,F)]
    D=conv(mul(A),mul(B))
    assert all(2*abs(d-c*S*f)<S*f for d,c,f in zip(D,C,F))
    assert gcd(k,11*23)==1
    M=23
    while M<=12*p*R**2:M*=23
    inv=pow(k,-1,M//23*11)
    x,y=pow(2,inv,M),pow(3,inv,M)
    assert pow(x,k,M)==2 and pow(y,k,M)==3
    T=[pow(x,h,M)*pow(y,j,M)%M for h,j in zip(a,b)]
    width=(p*M*M).bit_length()
    def pack(D):
        return sum((t*d%M)<<(width*i) for i,(t,d) in enumerate(zip(T,D)))
    Z=pack(A)*pack(B)
    for i,(c,t) in enumerate(zip(C,T)):
        u=(Z&((1<<width)-1))*pow(t,-1,M)%M
        assert (u if 2*u<M else u-M)==c
        Z>>=width
    assert Z==0
    return width,M.bit_length()

if __name__=='__main__':
    rng=Random(20261215)
    for k in [1,2,3,4,5,6,7,8,9,10,12,16,27,32,64,128]:
        for w in [3,8,16]:
            for m,r in [(417,0),(44,19),(43,10)]:
                print(k,w,m,r,*check(k,m,r,w,rng))
