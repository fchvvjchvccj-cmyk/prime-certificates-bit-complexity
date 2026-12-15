"""只从 n 计算粗糙块，核对首位或八次消元式。"""
from race_duo import *
from flint import fmpz_poly

def screen(n,M):
    if n<=1 or M<4 or (n-1)%(2*M)!=M:return False
    a=(n-1)//M%M
    if 5*n<2*a*M**4:return True
    if 5*n>=M**5:return False
    t,c,h,b=[n//(M**i)%M for i in range(1,5)]
    if not b:return True
    j=fmpz_poly([0,1])
    P=h*j-2*b
    Q=4*j**3
    poly=(t*j-2*j*j-c)*Q**2+2*t*P*Q-4*P**2
    assert poly.degree()==8
    # 采用整数根和递归单调段两个独立算法核对。
    from cubic_lattice import roots
    check,_=roots([int(x) for x in poly.coeffs()],M.bit_length())
    js=sorted(int(i) for i,_ in poly.roots() if 0<=i<1<<M.bit_length())
    assert sorted(check)==js
    for i in js:
        if not i:continue
        k,r=divmod(h*i-2*b,4*i**3)
        if r or k<1:continue
        x=1+2*M*(1+M*i)*k
        if 1<x<n and n%x==0:return False
    return True

def front(n):
    if n<5 or n%4!=1:return
    M=(n-1)&(1-n)
    if not screen(n,M):return
    R=1
    for j in range(5,2*isqrt(n.bit_length())+4,2):
        if j%3:R=lcm(R,j)
    D=gcd((n+1)//2,pow(3,R*(M//2),(n+1)//2)+1)
    if D<=1:return
    return M,R,D,(n+1)//(2*D)

def direct(n,d,a):
    if not (p:=front(n)):return False
    if not (1<=d<128 and 1<=a<128):return False
    M,R,D,m=p
    A=a*a+d
    if gcd(A*d,n)!=1:return False
    x=power((a,1),m,d,n)
    c,w=power(x,D,d,n)
    return bool(x[0] and c==0 and (d*w*w+A)%n==0)

def project(n,d,a):
    M,R,D,m=front(n)
    L=(n-1)//M
    assert L>=m and (L-m)%2==0
    h=pow(a*a+d,(L-m)//2,n)
    x,y=power((a,1),m,d,n)
    return d,h*x%n,h*y%n

def compact(n,d,x,y):
    if not (p:=front(n)):return False
    if not (1<=d<128 and 0<x<n and 0<=y<n):return False
    M,R,D,m=p
    return gcd(x,n)==1 and pow((x*x+d*y*y)%n,M//2,n)==n-1 and power((x,y),D,d,n)[0]==0

def unconditional(n,d,a):
    # 完整字退路。此处 d,a 有输入宽度，单次环乘要另计参数乘法。
    if not (0<d<n and 0<=a<n and jac(-d,n)==jac(a*a+d,n)==-1):return False
    if not (p:=front(n)):return False
    M,R,D,m=p
    x=power((a,1),m,d,n)
    c,w=power(x,D,d,n)
    return bool(x[0] and not c and (d*w*w+a*a+d)%n==0)

def rawD(n,code):
    if len(code)!=14 or any(t not in "01" for t in code):return False
    return direct(n,int(code[:7],2),int(code[7:],2))
