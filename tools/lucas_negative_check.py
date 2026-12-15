"""独立二次环幂、小域穷举、恶意证书、次数与整除边界。"""
from math import isqrt
from random import Random
from lucas_negative import N,S,K,M,run


def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def mul(x,y,n):
    a,b=x
    c,d=y
    return (a*c+3*b*d)%n,(a*d+b*c)%n


def power(x,m,n):
    h=(1,0)
    while m:
        if m&1:
            h=mul(h,x,n)
        x=mul(x,x,n)
        m//=2
    return h


def scale(pair,t,n):
    return tuple(x*t%n for x in pair)


def point(p,a):
    if a is None:
        return p-1,p-1
    d=pow(1-3*a*a,-1,p)
    return scale((1+6*a+3*a*a,1+2*a+3*a*a),d,p)


def proj(p,m,a):
    beta=point(p,a)
    return scale(power(beta,m,p),pow(-2,-(m//2),p),p)


def z(p,pair):
    return scale(mul(pair,pair,p),pow(-2,-1,p),p)


def exact(p,l,pair):
    u,v=pair
    assert (u*u-3*v*v+2)%p==0
    h=z(p,pair)
    assert power(h,l//2,p)==(p-1,0)
    if power(h,l//7,p)==(1,0):
        return False
    i=power(h,l//4,p)
    r=2*power(h,l//8,p)[0]%p
    A=(1+3*i[1])*pow(2,-1,p)%p
    t=A*A*pow(r*u,-1,p)%p
    assert i[0]==0 and r*r%p==2 and (A*A-A+1)%p==0 and (-2*u*u*t*t-A)%p==0
    return True


def small():
    seen=0
    for p in range(55,3000,56):
        if p%3!=1 or not prime(p):
            continue
        s=((p+1)&-(p+1)).bit_length()-1
        l=7<<s
        m=(p+1)//l
        pts=set()
        fiber={}
        passed=0
        for a in range(p+1):
            pt=point(p,None if a==p else a)
            pts.add(pt)
            w=z(p,pt)
            assert power(w,(p+1)//2,p)==(p-1,0)
            fiber[w]=fiber.get(w,0)+1
            pair=proj(p,m,None if a==p else a)
            ok=exact(p,l,pair)
            passed+=ok
            if a<p:
                short=run(p,s,1,m,a,terminal=False,packed=True)[0]
                assert bool(short)==ok
                if short:
                    assert point(p,short[0]) in (pair,scale(pair,-1,p))
                    assert run(p,s,1,m,cert=short,terminal=False,packed=True)[0]==short
                for mode in ("S","D"):
                    c=run(p,s,1,m,a,mode,terminal=False)[0]
                    assert c==(pair if ok else None)
        assert len(pts)==p+1 and set(fiber.values())=={2}
        assert passed==6*(p+1)//7
        assert 7*(passed-int(ok))>3*(1<<p.bit_length())
        print("穷举",p,m,passed-int(ok),ok)
        seen+=1
    assert seen
    for m in range(7,10000,14):
        p=56*m-1
        if p%3==1 and prime(p):
            hit=sum(exact(p,56,proj(p,m,a)) for a in range(p))
            assert hit+exact(p,56,proj(p,m,None))==6*(p+1)//7
            print("额外七",p,m,hit)
            break
    else:
        raise AssertionError


def adversarial():
    traces=[]
    for p in (113,167):
        u=next(i for i in range(p) if poly(p,i)==0)
        assert not any((u*u+2-3*v*v)%p==0 for v in range(p))
        traces.append(u)
    n=113*167
    a,b=traces
    u=a+113*((b-a)*pow(113,-1,167)%167)
    assert run(n,3,1,(n+1)//56,slim=True,cert=(u,),terminal=False)[0]==(u,)
    print("删范数",n,u,traces)
    total=0
    for n in range(55,12000,112):
        if n%3!=1 or prime(n):
            continue
        vs={}
        for v in range(n):
            vs.setdefault(3*v*v%n,v)
        for u in range(n):
            if poly(n,u)==0 and (u*u+2)%n in vs:
                assert not run(n,3,1,(n+1)//56,cert=(u,vs[(u*u+2)%n]))[0]
        total+=1
    # 模 7 上 B=−2 是伪十四阶，形状排除了此素因子。
    assert ((-2)**3-(-2)**2-2*(-2)+1)%7==0
    assert run(55,3,1,1,2)[1]=="非单位"
    assert run(55,3,1,1,cert=(2,),packed=True)[1]=="非单位"
    print("合数扫描",total,"非单位",run(55,3,1,1,2)[1])


def poly(n,u):
    b=-2*u*u-2
    for _ in range(2):
        b=(b*b-2)%n
    return (b**3-b*b-2*b+1)%n


def hidden():
    for p in (7,31,79,103,127,151,199,223,271):
        s=((p+1)&-(p+1)).bit_length()-1
        F=1<<s
        C=(p+1)//F
        hits=0
        for a in range(p+1):
            h=z(p,point(p,None if a==p else a))
            t=2*power(h,F//2,p)[0]%p
            x,y=1,t-1
            for _ in range(C//2):
                x,y=y,(t*y-x)%p
            good=x%p==0
            assert good==(power(h,F,p)!=(1,0))
            hits+=good
        assert hits==F*(C-1)
        print("奇块",p,F,C,hits)
    # 查找 C 合成、单靠最小因子窗口仍不够的新压缩正例。
    for P in range(54,600,6):
        r=P+1
        if not prime(r):
            continue
        for d in range(49,P):
            v=P*d+1
            C=r*v
            n=8*C-1
            if prime(v) and 49*C<=48*P*r*r and n>=(48*r+1)*(8*r-1) and prime(n):
                for a in range(1,16):
                    pt=point(n,a)
                    h=z(n,pt)
                    if power(h,8,n)!=(1,0):
                        tr=2*power(h,4,n)[0]%n
                        x,y=1,tr-1
                        for _ in range(C//2):
                            x,y=y,(tr*y-x)%n
                        assert not x%n
                        print("压缩",n,C,r,v,P,a,pt,x%n)
                        return
    raise AssertionError("没有压缩正例")


def sample():
    rng=Random(731)
    l=7**K<<S
    assert M==3*l+197 and N+1==M*l
    hit=0
    for _ in range(192):
        a,b,c=(rng.getrandbits(94) for _ in range(3))
        if a>=N:
            continue
        val=proj(N,M,a)
        ok=exact(N,l,val)
        hit+=ok
        for mode in ("S","D"):
            assert run(N,S,K,M,a,mode)[0]==(val if ok else None)
        assert run(N,S,K,M,a,slim=True)[0]==(val[:1] if ok else None)
        short=run(N,S,K,M,a,packed=True)[0]
        assert bool(short)==ok
        if short:
            assert point(N,short[0]) in (val,scale(val,-1,N))
            assert run(N,S,K,M,cert=short,packed=True)[0]==short
        assert run(N,S,K,M,a,parallel=True)[0]==(val if ok else None)
    assert hit==143
    h=proj(N,M,None)
    assert exact(N,l,h)
    assert run(N,S,K,M,mode="fixed")[0]==proj(N,M,0)
    q=6*(N+1)//7-1
    print("样例",hit,q,q/2**94,"期望随机位",94*2**94/q)
    for bad in ((N,1),(-1,1),(),(0,0),(1,1,1),(h[0]+1,h[1])):
        assert not run(N,S,K,M,cert=bad)[0]
    print("计价",[(x+y,(x+y)*4*97*96) for x,y in
          [(208696,44936),(40850,12100),(33242,12100),(32656,11900),(30166,12100)]])


if __name__=="__main__":
    sample()
    small()
    hidden()
    adversarial()
