"""单关系恢复。所有中心和行列式参数均由已知量确定。"""
from math import gcd,comb,isqrt,prod
from flint import fmpz_mat,fmpz_poly
from joint import short
from sync_gate import primes,prepare,verify_word

def plan(X,mods,lb,cap):
    # 每个指数的相邻比独立，严格比较整数即可取最优值。
    for D in range(2,cap+1):
        lhs=D**D*2**(D*(D-1)//2)*X**(D*(D-1))
        rhs=1
        powers=[]
        for m,b in zip(mods,lb,strict=True):
            a=0
            while a<D and m**(a+1)<b**D:a+=1
            lhs*=m**(a*(a+1))
            rhs*=b**(2*a*D)
            powers.append(a)
        if lhs<rhs:return D,powers
    return None

def join(D,powers,mods,z):
    assert all(m>1 and gcd(m,prod(mods[:j]))==1 for j,m in enumerate(mods))
    step=[prod(m**max(0,h-i) for m,h in zip(mods,powers)) for i in range(D)]
    assert len(z)==len(mods)==len(powers) and all(0<=h<=D for h in powers)
    rows=[]
    for j in range(D):
        row=[0]*D
        row[j]=step[j]
        for i in reversed(range(j)):
            for m,h,w in zip(mods,powers,z):
                if h<=i:continue
                t=m**(h-i)
                v=-sum(row[k]*comb(k,i)*w**(k-i) for k in range(i+1,j+1))
                c=step[i]//t
                row[i]+=v*pow(c,-1,t)*c
            row[i]%=step[i]
        rows.append(row)
    return rows

def window(n,A,delta,L,U,sides,cap,stats,force=False):
    # 载体条目依次给公开模数、方向及已证下界。返回零表示排除，空值表示未决。
    assert 1<L<=U<n and gcd(A,n)==1
    x0=-((delta-L)//A)
    x1=(U-delta)//A
    if x1<x0:return 0
    if x1-x0<4:
        stats['直查']+=x1-x0+1
        return next((d for i in range(x0,x1+1) if n%(d:=delta+A*i)==0),0)
    params=[(n,0,L)]+[v for v in sides if v[0]>1 and v[2]>1]
    mods,sigs,lb=zip(*params)
    X=x1-x0+1
    opt=plan(X,mods,lb,cap)
    if opt is None:return None
    D,hs=opt
    z=[((s-delta)*pow(A,-1,m)-x0)%m for m,s in zip(mods,sigs)]
    rows=join(D,hs,mods,z)
    weights=[X**k for k in range(D)]
    B=fmpz_mat([[a*t for a,t in zip(r,weights)] for r in rows])
    assert B.det()==X**(D*(D-1)//2)*prod(m**(h*(h+1)//2) for m,h in zip(mods,hs))
    bound=prod(b**h for b,h in zip(lb,hs))
    def good(row):
        if not any(row) or sum(map(abs,row))>=bound:return False
        if any(a%t for a,t in zip(row,weights)):return False
        f=fmpz_poly([int(a//t) for a,t in zip(row,weights)])
        for m,h,w in zip(mods,hs,z):
            g=f(fmpz_poly([w,1]))
            if any(g[k]%m**(h-k) for k in range(h)):return False
        return True
    r=short(B,good,force)
    stats['格']+=1
    stats['最大维数']=max(stats['最大维数'],D)
    stats['载体数']=max(stats['载体数'],sum(h>0 for h in hs))
    for t,_ in fmpz_poly([int(a//w) for a,w in zip(r,weights)]).roots():
        d=delta+A*(x0+int(t))
        if L<=d<=U and n%d==0:return d
    return 0

def ordinary(n,word,y,cap,stats):
    P=(n+1)&-(n+1)
    if not 5<=y<n or not verify_word(n,word,P,[2]):return '拒字段'
    ps=list(primes(y))
    for p in ps:
        stats['普通底']+=1
        if pow(p,n-1,n)!=1:return '合数'
    lower=prepare(ps,n.bit_length())
    L=max(P-1,y+1)
    while L<=isqrt(n):
        for delta in (-1,1):
            v=window(n,P,delta,L,min(2*L-1,isqrt(n)),[((n-1)//2,1,(lower(L)+1)//2)],cap,stats)
            if v is None:return '未决'
            if v:return '合数'
        L*=2
    return '素数'
