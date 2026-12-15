"""只读 n 的合数块发现与双元素验证。除数表及造例因子不进入验证器。"""
from math import gcd, isqrt, lcm

def parts(n):
    if n<=3 or n%12!=1:return
    M=(n-1)&(1-n)
    e=1
    while (n-1)%(3*e)==0:e*=3
    R=1
    for j in range(5,2*isqrt(n.bit_length())+4,2):
        if j%3:R=lcm(R,j)
    return M,e,R

def detect(n):
    if not (p:=parts(n)):return
    M,e,R=p
    u=(n+1)//2
    D=gcd(u,pow(3,R*(M//2),u)+1)
    if D<=1 or n>=(1+2*M*e*(M+1))*((M+2)*(M+1)-1):return
    return M,e,R,D,u//D

def mul(x,y,d,n):
    a,b=x;c,v=y
    return (a*c-d*b*v)%n,(a*v+b*c)%n

def power(x,k,d,n):
    assert k>0
    r=x
    for j in bin(k)[3:]:
        r=mul(r,r,d,n)
        if j=="1":r=mul(r,x,d,n)
    return r

def verify(n,d,a,b,mode=False):
    if not (params:=detect(n)):return False
    if not (1<=d<128 and 1<=a<128 and 1<b<128):return False
    M,e,R,D,m=params
    A=a*a+d
    if gcd(d*A,n)!=1:return False
    x=power((a,1),m,d,n)
    c,w=power(x,D,d,n)
    if c or (d*w*w+A)%n or not x[0]:return False
    z=pow(b,(n-1)//3,n)
    if (z*z+z+1)%n:return False
    if mode:
        assert (c,w)==power((a,1),(n+1)//2,d,n)
        assert pow(A,(n-1)//2,n)==n-1
        assert pow(b,n,n)==b%n
        assert gcd(2*x[0]*x[1],n)==1
    return True

def first(n):
    # 固定的有限候选顺序。只依赖 n，造例脚本隔离。
    if not detect(n):return
    for d in range(1,128):
        if jac(-d,n)!=-1:continue
        for a in range(1,128):
            if jac(a*a+d,n)!=-1:continue
            for b in range(2,128):
                z=pow(b,(n-1)//3,n)
                if (z*z+z+1)%n==0:return d,a,b
            return

def jac(x,n):
    x%=n
    s=1
    while x:
        while x%2==0:
            if n%8 in (3,5):s=-s
            x//=2
        if x%4==n%4==3:s=-s
        x,n=n%x,x
    return s if n==1 else 0

def raw(n,code):
    if len(code)!=21 or any(t not in "01" for t in code):return False
    return verify(n,*(int(code[j:j+7],2) for j in (0,7,14)))

def pack(t):return ''.join(format(x,'07b') for x in t)
