"""已知带号辅助因子的单字判据。所有通过结论均独立检验，不信任发现器。"""
from math import comb,gcd,isqrt
from time import perf_counter
from collections import Counter
from flint import fmpz,fmpz_poly,fmpz_mat

def dick(t,k,n,c=None,key="迹"):
    if not k:return 2%n
    t%=n
    if k==1:return t
    x,y=t,(t*t-2)%n
    if c is not None:c[key]+=2*k.bit_length()-1
    for b in bin(k)[3:]:
        z=(x*y-t)%n
        x,y=((x*x-2)%n,z) if b=="0" else (z,(y*y-2)%n)
    return x

def dbl(t,j,n,c,key):
    c[key]+=j
    for _ in range(j):t=(t*t-2)%n
    return t

def shape(n):
    if n<=5 or n%2==0:raise ValueError
    eps=1 if n%4==1 else -1
    P=(n-eps)&-(n-eps)
    M=(n-eps)//P
    if M<=1:raise ValueError
    return P,M,eps

def pack(n,p,t):
    P,M,_=shape(n)
    s=1 if p%4==1 else -1
    u=(p-s)//P
    b=n.bit_length()
    w=b.bit_length()
    r=u.bit_length()
    l=b-w-r
    if not (u>0 and p==P*u+s and p*p<=M and M%p==0 and l>0 and 0<=t<1<<l):
        raise ValueError
    return str(int(s<0))+format(r,f"0{w}b")+bin(u)[3:]+format(t,f"0{l}b")

def unpack(n,bits):
    P,M,_=shape(n)
    b=n.bit_length()
    w=b.bit_length()
    if type(bits)!=str or len(bits)!=b or set(bits)-set("01"):raise ValueError
    s=1-2*int(bits[0])
    r=int(bits[1:1+w],2)
    if not 1<=r<b-w:raise ValueError
    u=int("1"+bits[w+1:w+r],2)
    p=P*u+s
    if p<=1 or p*p>M or M%p:raise ValueError
    return p,s,int(bits[w+r:],2)

def basis(Y,A,a):
    # 各列用较低次数的纯模幂行居中，保持同一整格。
    mod=Y**a
    z=-pow(A,-1,Y)
    d=2*a+1
    rows=[]
    for i in range(d):
        r=[0]*d
        for k in range(i+1):
            c=comb(i,k)*pow(-z,i-k,mod)*Y**max(a-i,0)
            r[k]=(c+mod//2)%mod-mod//2
        r[i]=Y**max(a-i,0)
        for k in range(i-1,-1,-1):
            den=rows[k][k]
            q=(r[k]+den//2)//den
            for h in range(k+1):
                r[h]-=q*rows[k][h]
        rows.append(r)
    return z,rows

def run_lattice(Y,A,P,s,a,m,H,c,tag,trace=False):
    if gcd(Y,A)!=1:raise ValueError
    j=P.bit_length()-1
    d=2*a+1
    z,base=basis(Y,A,a)
    # 中心化后以整除和行列式同时验证整格。对高列再做精确三角消元。
    mod=Y**a
    def certified(row):
        return all(sum(row[i]*comb(i,k)*pow(z,i-k,mod) for i in range(k,d))%Y**(a-k)==0
                   for k in range(a))
    assert all(certified(row) for row in base)
    hz,den=H
    recovered=set()
    for t in range(m):
        lo,hi=j*hz*t,j*hz*(t+1)
        exp=[-(-((lo if i<a else hi)*(i-a))//(den*m)) for i in range(d)]
        sh=-min(exp)
        w=[1<<(x+sh) for x in exp]
        B=fmpz_mat([[x*w[k] for k,x in enumerate(row)] for row in base])
        c[tag+"最高位"]=max(c[tag+"最高位"],max(abs(int(x)).bit_length() for x in B.entries()))
        assert B.det()==Y**(a*(a+1)//2)*(1<<sum(e+sh for e in exp))
        start=perf_counter()
        from joint import short
        def ok(r):
            if not any(r) or any(x%y for x,y in zip(r,w)):return False
            return sum(map(abs,r))<((P**s//2)**a<<sh) and certified([int(x//y) for x,y in zip(r,w)])
        row=short(B,ok)
        c[tag+"约化秒"]+=perf_counter()-start
        c[tag+"窗"]+=1
        start=perf_counter()
        assert all(x%y==0 for x,y in zip(row,w))
        coeff=[int(x//y) for x,y in zip(row,w)]
        if not certified(coeff) or not any(coeff) or sum(map(abs,row))>=((P**s//2)**a<<sh):
            raise ArithmeticError("没有严格短行，不能宣称排除")
        c[tag+"复核秒"]+=perf_counter()-start
        start=perf_counter()
        roots=fmpz_poly(coeff).roots()
        c[tag+"取根秒"]+=perf_counter()-start
        for r,_ in roots:
            x=int(r)
            f=abs(1+A*x)
            if 1<f<Y and Y%f==0:
                assert f*(Y//f)==Y
                recovered.add(f)
        if recovered and not trace:return recovered
    return recovered

def known(Y,A,P,c,tag,force=False):
    if not force:
        if Y<(A-1)**2:return set()
        if Y<=A**3:
            s=1 if Y%A==1 else -1
            if (Y-s)%A:raise ValueError
            h=(s*Y-1)//A
            res=set()
            for i in range(-7,8):
                t=h%A+i*A
                r=t*t-4*((h-t)//A)
                if r>=0 and isqrt(r)**2==r:
                    f=abs(1+A*((t+isqrt(r))//2))
                    if 1<f<Y and Y%f==0:res.add(f)
            return res
    a,m,H,s=(2,3,(54,100),1) if A==P else (6,6,(156,100),2)
    return run_lattice(Y,A,P,s,a,m,H,c,tag)

def gates(n,p,s,t,c):
    P,M,_=shape(n)
    j=P.bit_length()-1
    w=dick(t,M//p,n,c,"主乘")
    y=dbl(w,j-2,n,c,"主乘")
    if not y or dick(y,p,n,c,"主乘"):return False
    u=(p-s)//P
    v=dick(t,u,p,c,"辅乘")
    return not dbl(v,j-2,p,c,"辅乘")

def power_mod(P,M,p,c):
    # 在同一分量读出原根的完整 p 部。用整除试探，不把这个性质当作 p 的素性证明。
    a=P
    while M%p==0:
        M//=p
        a*=p
        c["重数"]+=1
    return a

def verify(n,bits,c=None,force=False,full=True):
    if c is None:c=Counter()
    try:
        P,M,_=shape(n)
        p,s,t=unpack(n,bits)
        if P<2**128 or (2*n)**10>P**71:
            if max(p,n)>100000:return False
            # 仅用小输入直接穷举检验解码和代数接口。
            for Y,A in ((p,P),(n,P*p)):
                if any(Y%d==0 and d%A in (1,A-1) for d in range(2,isqrt(Y)+1)):return False
        else:
            if known(p,P,P,c,"辅",force):return False
            A=power_mod(P,M,p,c) if full and not force else P*p
            if known(n,A,P,c,"主",force):return False
        return gates(n,p,s,t,c)
    except (ArithmeticError,ValueError):
        return False

def refine(blocks,g,c):
    out=[]
    for r,flag in blocks:
        h=gcd(r,g)
        c["细分"]+=1
        if h>1:out.append((h,True))
        if h<r:out.append((r//h,flag))
    return out

def certify_block(d,P,c):
    if d%P not in (1,P-1):raise ArithmeticError
    while True:
        fs=known(d,P,P,c,"拆")
        if not fs:return d
        k=min(fs)
        d=min(k,d//k)

def extract(n,z,d,c,limit=None):
    P,M,_=shape(n)
    assert d>0 and d%2 and gcd(d,M)==1
    blocks=[(M,False)]
    for i in range(n.bit_length()//32 if limit is None else limit):
        c["探测"]+=1
        t=dick(z+5*i,d,M,c,"探乘")
        g=gcd(dbl(t,P.bit_length()-3,M,c,"探乘"),M)
        c["探测最大公因数"]+=1
        if g==1:continue
        blocks=refine(blocks,g,c)
        for r,ok in blocks:
            if ok and r*r<=M:return certify_block(r,P,c)
    return None

def generate(n,z,d,c,full=True):
    P,M,a=shape(n)
    b=n.bit_length()
    if P<2**128 or (2*n)**10>P**71 or not 0<=z<1<<b:raise ValueError
    p=extract(n,z,d,c)
    if not p:return None
    s=1 if p%4==1 else -1
    X=1<<(b-b.bit_length()-((p-s)//P).bit_length())
    for i in range(b//32):
        t=z%X+5*i
        if t>=X:break
        c["筛选"]+=1
        for y,r,h in [(t+2,n,-1),(t-2,n,-a),(t+2,p,-1),(t-2,p,-s)]:
            c["符号"]+=1
            if int(fmpz(y).jacobi(r))!=h:break
        else:
            word=pack(n,p,t)
            return word if verify(n,word,c,full=full) else None
    return None
