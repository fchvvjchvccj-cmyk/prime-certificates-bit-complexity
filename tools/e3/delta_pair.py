"""联合窗口同时运行两份一元交格。单个窗口无须独立满足高度门。"""
from math import prod,gcd,comb
from flint import fmpz_mat,fmpz_poly
from sync_lattice import join
from joint import exact

def plan(mods,width,lb,cap):
    for D in range(2,cap+1):
        K=D**D*2**(D*(D-1)//2)
        bound=1
        h=[]
        for m,l in zip(mods,lb,strict=True):
            a=0
            while a<D and m**(2*(a+1))<l**D:a+=1
            K*=m**(a*(a+1))
            bound*=l**a
            h.append(a)
        if K**2*width**(D*(D-1))<bound**(2*D):return D,h,K,bound

def pair(n,ranges,B1,B2,cap=12,force=False):
    # 联合整数下界由调用者的公开计数产生。空值表示未决。
    P=(n+1)&-(n+1)
    mods=(n,(n-1)//2,(n+1)//P)
    assert len(ranges)==2 and min(mods)>1 and min(B1,B2)>0
    W=[]
    for L,H in ranges:
        assert 1<L<=H<n
        t=(L+P)//P
        X=(H+1)//P-t+1
        if X<=0:return [],()
        W.append((t,X))
    opt=plan(mods,prod(X for t,X in W),(prod(l for l,h in ranges),B1,B2),cap)
    if not opt:return None
    D,h,K,bound=opt
    roots=[]
    norms=[]
    for (t,X),(L,H) in zip(W,ranges):
        z=[(a*pow(P,-1,m)-t)%m for a,m in zip((1,2,0),mods)]
        rows=join(D,h,mods,z)
        cols=[X**i for i in range(D)]
        mat=fmpz_mat([[v*w for v,w in zip(row,cols)] for row in rows])
        def clean(r):
            if not any(r) or sum(map(abs,r))**(2*D)>K*X**(D*(D-1)):return
            if any(v%w for v,w in zip(r,cols)):return
            f=fmpz_poly([int(v//w) for v,w in zip(r,cols)])
            for m,e,c in zip(mods,h,z):
                a=f(fmpz_poly([c,1]))
                if any(a[i]%(m**(e-i)) for i in range(e)):return
            return f
        r=None
        if not force:
            try:r=next((r for r in mat.lll().tolist() if clean(r)!=None),None)
            except (RuntimeError,ArithmeticError,ValueError):pass
        if r is None:r=exact(mat.tolist())[0]
        f=clean(r)
        if f is None:raise ArithmeticError('未取得合格短行')
        norms.append(int(sum(map(abs,r))))
        for v,_ in f.roots():
            q=P*(t+int(v))-1
            if L<=q<=H and n%q==0:roots.append(q)
    assert prod(norms)<bound
    return roots,(D,h,norms)

def triple_window(n,H,ranges,U,V,cap=12):
    # H 是最小端的已证上界，使用全深度同步。
    H=min(H,n//prod(l for l,r in ranges))
    if H<1:return [],()
    Q=(n+H-1)//H
    return pair(n,ranges,(U(Q)+3)//4,(V(n)+H)//(H+1),cap)

def all_pairs(n,lo,H,U,V,cap):
    # x 介于 lo 与 H。两套窗口只需检查其积可能等于 n/x 的组合。
    from math import isqrt
    maximum=isqrt(n//lo)
    a=lo
    tried=0
    while a<=maximum:
        b=min(2*a-1,maximum)
        c=max(a,(n+H*b-1)//(H*b))
        while c<=n//(lo*a):
            d=min(2*c-1,n//(lo*a))
            out=triple_window(n,H,[(a,b),(c,d)],U,V,cap)
            tried+=1
            if out is None:return '未决',tried
            if out[0]:return out[0][0],tried
            c=d+1
        a=b+1
    return '已排除',tried

def combined(n,word,y1,y2,d,cap):
    from delta_gate import verify,counts,primes,split
    j=((n+1)&-(n+1)).bit_length()-1
    v,r=verify(n,word,y1,y2,j,d)
    if v!='未决' or min(r[k] for k in ('split','square','five'))<=0:return v,0
    b=n.bit_length()
    U,V=counts(primes(y1),b,d,False),counts(dict(split(y2)),b,d,True)
    ans,t=all_pairs(n,max(3,(1<<j)-1,y1+1),r['X'],U,V,cap)
    return ('素数' if ans=='已排除' else ans),t

if __name__=='__main__':
    from fractions import Fraction as F
    k=F(2,3)
    def psi(B):
        a=1/B
        t=k+a
        return 4*a-2*t+(1+k*k)*t*t+(k+t-1)**2/(1-a)
    assert psi(F(35,4))==F(7387,3075975)
    assert psi(F(8783433289,10**9))>0>psi(F(8783433290,10**9))
    # 给定联合整除下界的接口单测。不假定合数通过底数门。
    from sync_gate import primes
    import itertools
    for P in (16,32,64):
        ps=[q for q in primes(35000) if q%P==P-1]
        for x,y,z in itertools.combinations(ps[:35],3):
            n=x*y*z
            if n%(2*P)!=P-1:continue
            def terms(t):
                return (t,gcd(t-1,n-1)//2,gcd(t+1,n+1)//P)
            a,b=terms(y),terms(z)
            if min(a[1:]+b[1:])<2:continue
            for w in [4,6,10]:
                ranges=[(v-P,v+(w-2)*P) for v in [y,z]]
                if ranges[0][0]<=1 or ranges[0][1]>=ranges[1][0]:continue
                mods=[n,(n-1)//2,(n+1)//P]
                opt=plan(mods,w*w,[v*t for v,t in zip(a,b)],9)
                if not opt:continue
                D,h,K,B=opt
                if min(h)<1:continue
                signs=[K*w**(D*(D-1))<prod(s**r for s,r in zip(t,h))**(2*D) for t in (a,b)]
                if sum(signs)!=1:continue
                for force in (False,True):
                    r=pair(n,ranges,a[1]*b[1],a[2]*b[2],9,force)
                    assert r and r[0]
                    print(n,P,x,a,b,w,signs,force,r)
                raise SystemExit
    raise ArithmeticError('样例未找到')
