"""只从公开字提取辅助块。终检只认实际真因子，平方近似绝不接受为分解。"""
from math import gcd, isqrt, prod, lcm, comb
from itertools import product

def trace(a,e,n):
    if not e:return 2%n
    x,y=a%n,(a*a-2)%n
    for c in bin(e)[3:]:
        z=(x*y-a)%n
        x,y=(z,(y*y-2)%n) if c=="1" else ((x*x-2)%n,z)
    return x

def rr(h):
    return lcm(*range(1,4*isqrt(7*h)+8,2))

def extract(n,s,h,kind,a,depth):
    m=1<<h
    z=n-s
    z//=z&-z
    r=rr(h)
    w=pow(a,r*m//2,z) if kind=="pow" else trace(a,r*m//4,z)
    rows=[]
    for j in range(depth):
        d=gcd(z,w+(kind=="pow"))
        rows.append(d)
        if j+1<depth:w=(w*w-(2 if kind=="tr" else 0))%z
    return rows

def tables(n,m,k,signed,limit=None):
    # 逐位整除，最后一位强制由剩余商给出。
    e=2*k
    top=n//m**e if not signed else 2*n//(m-1)**e
    caps=[top*(comb(e,i)+2*comb(k,i)+(i==0)) for i in range(e)]
    def visit(w,j,p):
        if j==e:
            if 0<w<=top:yield p+[w]
            return
        a=caps[j]
        lo=-a if signed else 0
        hi=a
        if not signed and limit is not None:hi=min(hi,limit)
        for t in range(lo+(w-lo)%m,hi+1,m):
            yield from visit((w-t)//m,j+1,p+[t])
    yield from visit(n,0,[])

def split(n,m,d,count):
    k=len(d)//2
    D=d[-1]
    q=[0]*k+[2*D]
    for j in range(k-1,-1,-1):
        w=sum(q[i]*q[k+j-i] for i in range(j+1,k))
        if w%(4*D):return
        q[j]=d[k+j]-w//(4*D)
    delta=q[0]**2-4*D*d[0]
    if delta<0:return
    count[1]+=1
    u=isqrt(delta)
    if u*u!=delta:return
    v=0
    for c in q[::-1]:v=v*m+c
    if v<=u or v*v-delta!=4*D*n:return
    count[2]+=1
    a=gcd(n,v+u)
    if 1<a<n:return a

def search(n,m,k,signed):
    count=[0,0,0]
    for d in tables(n,m,k,signed):
        count[0]+=1
        if (r:=split(n,m,d,count)):return r,count
    return None,count

def plan(n,s,h,kind,a,indices):
    if n<=3 or n%2!=1 or s not in (-1,1) or not 3<=h<=n.bit_length():return
    if kind not in ('tr','pow') or not 2<=len(indices)<=4 or not all(0<=i<=5 for i in indices):return
    m=1<<h
    k=len(indices)
    if 64*n>m**(2*k+1) or (kind,a) not in (('tr',5),('pow',3)):return
    rows=extract(n,s,h,kind,a,max(indices)+1)
    ds=[rows[i] for i in indices]
    if min(ds)<=1 or (n-s)%prod(ds):return
    r,c=search(n,m,k,kind=='tr')
    if r is None:return ds,c

def check(n,s,ds,z):
    if not 0<=z<n:return False
    P=prod(ds)
    op=pow if s==1 else trace
    target=1 if s==1 else 2
    if op(z,P,n)!=target:return False
    return prod((op(z,P//d,n)-target)%n for d in set(ds))%n!=0

def blind(n,s,h,kind,a,indices,seed,projected):
    p=plan(n,s,h,kind,a,indices)
    if not p or not 0<=seed<n:return False
    ds,_=p
    z=seed if projected else (pow if s==1 else trace)(seed,(n-s)//prod(ds),n)
    return check(n,s,ds,z)
