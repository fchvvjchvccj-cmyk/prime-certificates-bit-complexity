"""第31轮。只从 n 发现 A 和匿名余块，不接收其分解。"""
from math import gcd,isqrt,lcm,prod

def ceildiv(a,b):
    return -(-a//b)

def params(h):
    H=1<<h
    w=8*h+1
    r=lcm(*range(1,w+1,2))
    z=1
    while 3*z*w<=H*H:z*=3
    return H,w,z,z*r

def aux(n,h,a=5):
    H,w,z,R=params(h)
    c=n-1
    c//=c&-c
    x=pow(a,R*(H//2),c)
    return gcd(c,x*x+1),gcd(c,x+1),x

def smallprime(A,H):
    # 已经证明所有素因子均为 1 mod 2H。只排除这种分解。
    m=2*H
    if A<=1 or (A-1)%m or A>=m**3:return False
    u=(A-1)//m
    d,r=divmod(u,m)
    # 两个正乘子的积≤d，和≤d+1。r=0 时也检查一次进位。
    for s in (r,r+m):
        j=(u-s)//m
        if s<2 or j<1:continue
        delta=s*s-4*j
        if delta>=0 and isqrt(delta)**2==delta:return False
    return True

def band(n,A,H,s=1):
    if n<=3 or A<4 or H<1 or s not in (-1,1) or (n-s)%A:raise ValueError()
    C=(n-s)//A
    lo=max(H*H,ceildiv(H*C-H*H,A*H+1))
    hi=(H*C+H*H)//(A*H-1)
    return C,lo,hi

def exclude(n,A,H,s=1,limit=64):
    C,lo,hi=band(n,A,H,s)
    if hi-lo>=limit:return None
    roots=gcds=0
    for d in range(lo,hi+1):
        R=C-A*d
        delta=R*R-4*s*d
        if delta<0:continue
        roots+=1
        U=isqrt(delta)
        if U*U!=delta:continue
        gcds+=1
        g=gcd(n,A*d+C+U)
        if 1<g<n:return g,hi-lo+1,roots,gcds
    return 1,max(hi-lo+1,0),roots,gcds

def screen(n,A,B,H,s=1,limit=64):
    _,lo,hi=band(n,A,H,s)
    count=max(0,hi-lo+1)
    if count>limit or H<2 or B<2:return
    # 真分解给 f|B 且 f²|D，互素时整窗一次排除。
    r=1
    for d in range(lo,hi+1):r=r*d%B
    if gcd(B,r)==1:return 1,count,0,0
    return exclude(n,A,H,s,limit)

def front(n):
    if n<=3 or n%2==0:return
    h=(n.bit_length()+9)//10
    if h<3:return
    H=1<<h
    A,B,_=aux(n,h)
    if min(A,B)<=1 or (n-1)%(A*B) or not smallprime(A,H):return
    e=screen(n,A,B,H+1)
    if e and e[0]==1:return A,B,h,e

def smooth(n,bound=11):
    # 连续样本对照。只试除到公开常数，不请求余块的分解。
    if n<=3 or n%2==0 or bound<3 or bound%2==0:return
    B=n-1
    B//=B&-B
    A=1
    tags=[]
    for q in range(3,bound+1,2):
        if B%q==0:tags.append(q)
        while B%q==0:A*=q;B//=q
    if A<4 or B<=1:return
    e=screen(n,A,B,bound+2)
    if e and e[0]==1:return A,B,tags,e

def smoothcheck(n,z):
    if not (v:=smooth(n)):return False
    A,B,tags,_=v
    if not 0<z<n or pow(z,A*B,n)!=1:return False
    w=pow(z,A,n)-1
    for q in tags:w=w*(pow(z,A*B//q,n)-1)%n
    return w%n!=0

def gate(n,A,B,z):
    if not 0<z<n:return False
    x=pow(z,B,n)
    y=pow(z,A,n)
    return pow(x,A,n)==1 and (x-1)*(y-1)%n!=0

def twin(n,A,B,x,y):
    # 使用完整指数的两字保底。每个标签可以选不同底数。
    N=n-1
    for a in (x,y):
        if pow(a,N,n)!=1:return False
    w=1
    for q in (A,B):
        v=pow(x,N//q,n)
        if v==1:v=pow(y,N//q,n)
        w=w*(v-1)%n
    return bool(w)

def read(n,bits):
    b=n.bit_length()
    if not bits or bits[0] not in "01":return False
    if len(bits)!=1+(1+int(bits[0]))*b or set(bits)-{'0','1'}:return False
    if not (v:=front(n)):return False
    A,B=v[:2]
    x=int(bits[1:b+1],2)
    if bits[0]=='0':return gate(n,A,B,x)
    return twin(n,A,B,x%n,int(bits[b+1:],2)%n)

def make(n):
    if not (v:=front(n)):return
    A,B=v[:2]
    b=n.bit_length()
    for i in (2,3,5,7):
        z=pow(i,(n-1)//(A*B),n)
        if gate(n,A,B,z):return '0'+format(z,f'0{b}b'),i
