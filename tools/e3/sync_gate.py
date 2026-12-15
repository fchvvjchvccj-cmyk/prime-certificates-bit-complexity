"""第四十三轮。高斯双侧验证、同步二部、缺失标签修复。"""
from collections import Counter
from math import gcd,isqrt,prod,comb
from functools import lru_cache
from probe import dick
ONE=(1,0)

class Ring:
    def __init__(self,n):
        self.n=n
        self.cost=Counter()
    def mul(self,x,y):
        a,b=x
        c,d=y
        self.cost['平方' if x==y else '乘']+=1
        return ((a*c-b*d)%self.n,(a*d+b*c)%self.n)
    def bar(self,x):
        return x[0],-x[1]%self.n
    def power(self,x,h):
        if not h:return ONE
        z=x
        for bit in bin(h)[3:]:
            z=self.mul(z,z)
            if bit=='1':z=self.mul(z,x)
        return z
    def param(self,c):
        n=self.n
        y=pow((c*c+1)%n,-1,n)
        return (1-2*y)%n,2*c*y%n
    def encode(self,x):
        return x[1]*pow(1-x[0],-1,self.n)%self.n
    def log(self,w,x,j):
        # 低半投影，剥掉后再求高半。末端逐项检查成员关系。
        if j==1:
            if x==ONE:return 0
            if x==w:return 1
            raise ValueError('非同步投影')
        a=j//2
        t=self.log(self.power(w,1<<(j-a)),self.power(x,1<<(j-a)),a)
        rest=self.mul(x,self.power(self.bar(w),t))
        return t+(self.log(self.power(w,1<<a),rest,j-a)<<a)

def primes(y):
    sieve=bytearray([1])*(y+1)
    for p in range(2,y+1):
        if not sieve[p]:continue
        yield p
        for i in range(p*p,y+1,p):sieve[i]=0

def split(y):
    # 每个有理分裂素数只取正象限的一个方向。
    s={p for p in primes(y) if p%4==1}
    out={}
    for a in range(1,isqrt(y)+1):
        for b in range(1,min(a,isqrt(y-a*a))+1):
            p=a*a+b*b
            if p in s:out[p]=(a,b)
    assert set(out)==s
    return sorted(out.items())

def counts(ps,top,signed=False):
    # 以向上舍入的二进对数为费用。正负号对应两种方向，零次只记一次。
    tab=[1]+[0]*top
    for w,m in Counter((p-1).bit_length() for p in ps).items():
        vals=[comb(m+j-1,j) for j in range(top//w+1)]
        if signed:
            vals=[sum(comb(m,k)*vals[j-k] for k in range(min(m,j)+1)) for j in range(len(vals))]
        tab=[sum(vals[j]*tab[t-w*j] for j in range(t//w+1)) for t in range(top+1)]
    for k in range(1,len(tab)):tab[k]+=tab[k-1]
    return tab

def prepare(ps,b,signed=False):
    y=max(ps)
    tab=counts(ps,b,signed)
    def at(L):
        if L<4:return 1
        v=L//4
        r=0
        while v>=y:
            r+=1
            v//=y
        return max(comb(len(ps)+r,r),tab[(L//4).bit_length()-1])
    return at

def smooth(n,y):
    M=n+1
    P=M&-M
    M//=P
    A=P
    labels=[2]
    for p in primes(y):
        if M%p==0:
            labels.append(p)
            while M%p==0:
                A*=p
                M//=p
    return A,labels

def verify_word(n,word,A,tags):
    # A、标签均由公开分解函数给定。先拒超长，再只读规范值。
    b=n.bit_length()
    if n%4!=3 or n<7 or len(word)!=b or set(word)-set('01'):return False
    c=int(word,2)
    if c>=n or gcd(c*c+1,n)!=1:return False
    w=Ring(n).param(c)
    if (w[0]**2+w[1]**2)%n!=1:return False
    t=2*w[0]%n
    if dick(t,A//4,n)!=0:return False
    v=1
    for r in tags:
        if r!=2:v=v*(2-dick(t,A//r,n))%n
    return gcd(v,n)==1

def repair(n,z,A,tags,limit,filter2=True):
    K=n+1
    ring=Ring(n)
    W=ONE
    missing=set(tags)
    for j in range(limit):
        c=(z+j)%n
        if filter2 and 2 in missing and jacobi(c*c+1,n)!=-1:continue
        try:g=ring.param(c)
        except ValueError:return None,ring.cost
        R=1
        for r in missing:
            t=K
            while t%r==0:
                R*=r
                t//=r
        ring.cost['投影']+=1
        W=ring.mul(W,ring.power(g,K//R))
        missing={r for r in missing if ring.power(W,A//r)==ONE}
        if not missing:
            try:word=format(ring.encode(W),f'0{n.bit_length()}b')
            except ValueError:break
            if verify_word(n,word,A,tags):return word,ring.cost
            break
    return None,ring.cost

def jacobi(a,n):
    sign=1
    while a%n:
        a%=n
        while a%2==0:
            a//=2
            if n%8 in (3,5):sign=-sign
        if a%4==n%4==3:sign=-sign
        a,n=n,a
    return sign if n==1 else 0

def synced(n,word,y):
    # 有限充分门。过不了计数仅为未决。非素数情况下不假设有离散对数。
    if n<7 or n%4!=3 or not 5<=y<n:return '拒字段',None
    b=n.bit_length()
    P=(n+1)&-(n+1)
    M=(n+1)//P
    if not verify_word(n,word,P,[2]):return '拒字段',None
    a=Ring(n)
    w=a.param(int(word,2))
    if a.power(w,P//2)!=(n-1,0):return '拒字段',None
    data=split(y)
    for p,x in data:
        if n%p==0:return '真因子',p
        if a.power(x,n)!=a.bar(x):return '合数',p
        eta=a.mul(a.mul(x,x),(pow(p,-1,n),0))
        t=a.power(eta,M)
        try:l=a.log(w,t,P.bit_length()-1)
        except ValueError:return '合数',p
        if a.power(w,l)!=t:return '合数',p
    ps=[p for p,_ in data]
    u,v=prepare(ps,b),prepare(ps,b,True)
    # 二因子时大端两侧下界同时落到分裂因子的前驱，必须覆盖大端的全部窗。
    L=isqrt(n)
    while L<=n//max(3,P-1):
        if u(L)*v(L)<4*L:return '未决分裂',a.cost
        L*=2
    # 每个因子收至多 P/(P-1)，以复合的最少三份为最差。
    if v(n)*(P-1)**3<=P*n:return '未决容量',a.cost
    return '素数',a.cost
