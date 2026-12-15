"""联合标签单字验证。小素数源和余类排除均由验证器重建。"""
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt,prod,comb
from flint import fmpz,fmpz_mat,fmpz_poly
from probe import shape,known,dick

def exact(rows):
    # 朴素精确后备。每次换行后重算正交投影，取最近整数时平局取偶。
    B=[list(map(int,r)) for r in rows]
    n=len(B)
    def dot(u,v):return sum(a*b for a,b in zip(u,v))
    def gram(k):
        G=[];L=[];mu=[]
        for r in B[:k+1]:
            m=[Fraction(dot(r,g),l) for g,l in zip(G,L)]
            z=[x-sum(c*y for c,y in zip(m,col)) for x,col in zip(r,zip(*G))] if G else r
            G.append(z);L.append(dot(z,z));mu.append(m)
        return mu,L
    k=1
    while k<n:
        for j in range(k-1,-1,-1):
            mu,L=gram(k)
            a=round(mu[k][j])
            if a:B[k]=[x-a*y for x,y in zip(B[k],B[j])]
        mu,L=gram(k)
        if L[k]>=(Fraction(3,4)-mu[k][-1]**2)*L[k-1]:k+=1
        else:
            B[k-1],B[k]=B[k],B[k-1]
            k=max(1,k-1)
    return B

def short(B,check,force=False):
    if not force:
        try:
            L=B.lll(delta=.99,eta=.501).tolist()
            for r in sorted(L,key=lambda v:sum(map(abs,v))):
                if check(r):return r
        except (ArithmeticError,ValueError,RuntimeError):pass
    for r in exact(B.tolist()):
        if check(r):return r
    raise ArithmeticError("未满足严格范数，不能排除")

def recover(n,A,r,c,force=False):
    # 任意可逆余类。分段内用确定性约化，直接搜索处理短段。
    assert gcd(n,A)==gcd(r,A)==1 and (8*A)**4>=n
    b=n.bit_length()
    for j in range(b//2+1):
        lo=1<<j
        hi=min(2*lo-1,isqrt(n))
        x=max(lo,2)
        x+=(r-x)%A
        U=lo//(4096*A)
        while x<=hi:
            if U<2:
                c['直接']+=1
                if not n%x:return x
                x+=A
                continue
            t=max(0,b-1-2*j)
            D=4
            while D*(b+t*t)<8*b*b:D*=2
            # 用整数比较替代对数舍入。
            a=0
            while n**(2*a+1)<lo**(2*D):a+=1
            z=-x*pow(A,-1,n)%n
            rows=[[comb(i,k)*(-z)**(i-k)*n**max(0,a-i)*U**k if k<=i else 0
                   for k in range(D)] for i in range(D)]
            def ok(row):
                if not any(row) or sum(map(abs,row))>=lo**a:return False
                if any(v%U**i for i,v in enumerate(row)):return False
                h=[int(v//U**i) for i,v in enumerate(row)]
                return all(sum(h[i]*comb(i,k)*z**(i-k) for i in range(k,D))%n**(a-k)==0 for k in range(a))
            row=short(fmpz_mat(rows),ok,force)
            c['格']+=1
            for y,_ in fmpz_poly([int(v//U**i) for i,v in enumerate(row)]).roots():
                d=x+A*int(y)
                if 1<d<n and n%d==0:return d
            x+=A*U
    return None

def factors(M,limit,c):
    out={}
    for r in range(3,limit+1,2):
        c['试除']+=1
        if not M%r:
            v=1
            while not M%r:
                M//=r;v*=r
                c['重数']+=1
            out[r]=v
            if M==1:break
    return out

def trace(t,k,n,c):
    a=(k&-k).bit_length()-1
    l=k>>a
    w=l.bit_length() if l>1 else 0
    c['平方']+=w+a;c['乘']+=max(0,w-1)
    c['指数位']+=k.bit_length()
    c['复合']+=1
    t=dick(t,l,n)
    for _ in range(a):t=(t*t-2)%n
    return t

def tree(tags,how,c):
    if len(tags)==1:return next(iter(tags)),None,None
    if how=='个数':i=len(tags)//2
    else:
        weights=[r.bit_length() if how=='位长' else tags[r].bit_length() for r in tags]
        i=min(range(1,len(tags)),key=lambda i:abs(sum(weights)-2*sum(weights[:i])))
    r=list(tags)
    a=tree({x:tags[x] for x in r[:i]},how,c)
    b=tree({x:tags[x] for x in r[i:]},how,c)
    c['建树']+=1
    return a[0]*b[0],a,b

def leaves(t,k,n,tags,c,how):
    root=tree(tags,how,c)
    out={}
    def visit(node,v,d):
        r,a,b=node
        c['深度']=max(c['深度'],d)
        if a is None:out[r]=v
        else:
            visit(a,trace(v,b[0],n,c),d+1)
            visit(b,trace(v,a[0],n,c),d+1)
    visit(root,trace(t,k//root[0],n,c),1)
    return out

def verify(n,bits,c,how='个数',cap=None):
    b=n.bit_length()
    if type(bits)!=str or len(bits)!=b or set(bits)-set('01'):return False
    try:P,M,e=shape(n)
    except ValueError:return False
    todo=factors(M,b,c)
    A=P*prod(todo.values())
    if not todo or (8*A)**4<n:return False
    if n<=A**3:
        if known(n,A,P,c,'主'):return False
    elif any(recover(n,A,r,c) for r in (1,-1)):return False
    z=int(bits,2)
    g=1
    for j in range(b//32 if cap is None else min(cap,b//32)):
        t=(z+5*j)%n
        c['位置']+=1
        for a,d in [(t+2,-1),(t-2,-e)]:
            c['符号']+=1
            if fmpz(a).jacobi(n)!=d:break
        else:
            c['长迹']+=1
            w=leaves(t,P*M//4,n,todo,c,how)
            r=min(todo)
            if trace(w[r],r,n,c):return False
            for r,v in w.items():
                if v:
                    del todo[r]
                    g=g*v%n;c['合乘']+=1
                    if not g:return False
            if not todo:return True
    return False
