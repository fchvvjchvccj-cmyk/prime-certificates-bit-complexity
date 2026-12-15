"""双参数、双标量及单类格终检。选择命中样例和独立核验分开。"""
from math import gcd, prod, isqrt
from itertools import count
from twin_check import jac

def trace(t,k,m):
    u,v = 2,t%m
    for h in bin(k)[2:]:
        c=(u*v-t)%m
        u,v = ((u*u-2)%m,c) if h=='0' else (c,(v*v-2)%m)
    return u

def two(m):
    return m&-m

def scalar(n,F,H,w,v):
    # 此例的 F、H 只含经固定检查的 3、5。
    if not (n%2 and n>1 and (n-1)%F==0 and (n+1)%H==0):
        return False
    if F!=3**27 or H!=5**20:
        return False
    f,h=two(n-1)*F,two(n+1)*H
    d,t=(w*w+4)%n,(w*w+2)%n
    a=d*v*v%n
    return (gcd(w,n)==1 and jac(d,n)==-1 and pow(a,f,n)==1
        and trace(t,h,n)==2 and gcd(prod(pow(a,f//q,n)-1 for q in (2,3))
        *prod(trace(t,h//q,n)-2 for q in (2,5)),n)==1)

def packed(n,F,H,c,A):
    # 首一二次式 X²−cX+A，不用模逆、Jacobi 或选择标签。
    if not (n>1 and n%2 and F==3**27 and H==5**20
            and (n-1)%F==0 and (n+1)%H==0):
        return False
    f,h=two(n-1)*F,two(n+1)*H
    def V(k):
        t,u,a=2,c,1
        for e in bin(k)[2:]:
            m=(t*u-c*a)%n
            if e=='0':
                t,u,a=(t*t-2*a)%n,m,a*a%n
            else:
                t,u,a=m,(u*u-2*A*a)%n,a*a*A%n
        return t
    return (pow(A,f//2,n)==n-1 and V(h//2)==0 and
            gcd((pow(A,f//6,n)+1)*V(h//10),n)==1)

def lattice(n,m):
    import cubic_lattice as cl
    b=n.bit_length()
    assert b>=290 and m**10>=n**3 and gcd(n,m)==1
    h=(b+31)//32
    rows=cl.basis(n,m,1,3)
    hits=set()
    total=[]
    for j in range(32):
        if j*h>=b:
            break
        U,V=1<<((j+1)*h),1<<(b-j*h)
        found,_,stat=cl.one(n,m,1,3,U,V,rows)
        total.append(stat)
        for x in found:
            if 1<<(j*h)<=x<U and 1<x<n and x%m==1 and n%x==0:
                hits.add(x)
    print('窗口',len(total),'格记录',list(map(sum,zip(*total))),'真因子',sorted(hits),flush=True)
    return hits

def generate(n,x,F,H):
    d=(x*x+4)%n
    if gcd(x,n)!=1 or jac(d,n)!=-1:
        return
    inv=lambda a:pow(a,-1,n)
    y=4*inv(x)%n
    ds=d,(y*y+4)%n
    def mul(a,b):
        return ((a[0]*b[0]+d*a[1]*b[1])%n,(a[0]*b[1]+a[1]*b[0])%n)
    def power(a,k):
        if k<0:
            e=inv((a[0]**2-d*a[1]**2)%n)
            return power((e*a[0]%n,-e*a[1]%n),-k)
        t=(1,0)
        while k:
            if k&1:
                t=mul(t,a)
            a=mul(a,a)
            k//=2
        return t
    def bar(a):
        return (a[0],-a[1]%n)
    # 第二根的根号系数为 1/x。
    rs=((x*inv(2)%n,inv(2)),(y*inv(2)%n,inv(x)))
    if any(mul(r,bar(r))!=(n-1,0) for r in rs):
        return
    assert mul(((rs[0][0]-1)%n,rs[0][1]),rs[1])==((rs[0][0]+1)%n,rs[0][1])
    # 故意取两个目标均需第二底数的样例。
    m=[(pow(a,(n-1)//3,n)-1)%n for a in ds]
    k=[(trace((a-2)%n,(n+1)//5,n)-2)%n for a in ds]
    if m[0] or not m[1] or k[0] or not k[1]:
        return
    C=prod(t[0]**2-d*t[1]**2 for t in (m,k))
    assert jac(d*C*C,n)==-1
    assert all(pow(a,(n-1)//2,n)==n-1 and trace(a-2,(n+1)//2,n)==n-2 for a in ds)
    u=[(n-1)//two(n-1),(n-1)//F]
    v=[(n+1)//two(n+1),(n+1)//H]
    S=pow(d,(u[0]-1)//2,n)*pow(ds[1],u[1]//2,n)%n
    Z=mul(power(rs[0],v[0]),power(rs[1],v[1]))
    w,z=2*Z[0]%n,2*Z[1]%n
    val=S*inv(z)%n
    assert (w*w+4-d*z*z)%n==0
    assert scalar(n,F,H,w,val)
    G=[mul(rs[0],(0,1)),mul(rs[1],(0,2*inv(x)%n))]
    W=(1,0)
    for g,a,b in zip(G,u,v):
        W=mul(W,mul(power(g,(a+b)//2),power(bar(g),(a-b)//2)))
    assert W==mul((0,S),Z)
    assert mul(W,bar(W))==(d*S*S%n,0)
    assert mul(W,power(bar(W),-1))==mul(Z,Z)
    # 独立从四个非负指数合成，不借用 Z 和 S。
    P=(1,0)
    for g,a,b in zip(G,u,v):
        if a<b:
            a+=n-1
        P=mul(P,mul(power(g,(a+b)//2),power(bar(g),(a-b)//2)))
    C,A=2*P[0]%n,mul(P,bar(P))[0]
    assert A==d*S*S%n and (C*C-A*(w*w+4))%n==0
    assert packed(n,F,H,C,A)
    return w,val,C,A

def small():
    cases=0
    for p in range(3,500,2):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        xs=[x for x in range(1,p) if jac(x*x+4,p)==-1]
        for sign in (-1,1):
            for q in range(3,p+2,2):
                if (p+sign)%q or any(q%j==0 for j in range(2,isqrt(q)+1)):
                    continue
                def fails(x):
                    a=x*x+4
                    return pow(a,(p-1)//q,p)==1 if sign==-1 else trace(a-2,(p+1)//q,p)==2
                cnt=sum(fails(x) and fails(4*pow(x,-1,p)%p) for x in xs)
                c=4 if sign==-1 else 2
                assert (2*cnt-(p+1)/(q*q))<=c*p**0.5
                cases+=1
    print('小素数单项回归',cases)

def main():
    small()
    F,H=3**27,5**20
    M=8*F*H
    # n≡5 mod 8、n≡1 mod F、n≡−1 mod H。
    base=1+4*F+8*F*((-2-4*F)*pow(8*F,-1,H)%H)
    base+=((2**299-base+M-1)//M)*M
    for n in count(base,M):
        if pow(2,n-1,n)!=1:
            continue
        assert two(n-1)==4 and two(n+1)==2 and M**3<n
        for x in range(1,2000):
            ans=generate(n,x,F,H)
            if ans:
                break
        if ans:
            break
    print('n,M,F,H,x,w,v,c,A',n,M,F,H,x,*ans,flush=True)
    assert not packed(n,F,H,ans[2],0)
    assert not packed(n,F,H,0,ans[3])
    assert not lattice(n,M)
    assert not scalar(n,F,H,ans[0],0)
    # 合数对照检查同一余类的格窗口。并未假设通过阶门。
    y=M+1
    z=(n//y//M)*M+(n%M)*pow(y,-1,M)%M
    assert y in lattice(y*z,M)

if __name__=='__main__':
    main()
