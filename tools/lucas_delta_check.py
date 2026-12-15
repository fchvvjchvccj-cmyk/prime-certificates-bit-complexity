"""差商独立核对。所有多项式都先作整数递推，模环不除以两迹之差。"""
from collections import Counter
from math import gcd,isqrt
from random import Random
from lucas_negative_check import mul,scale,power,point,proj,z
from lucas_delta import Graph,N,S,K,L,M,execute,G,H


def D(x,j,n):
    u,v=2,x
    for digit in bin(j)[2:]:
        cross=u*v-x
        if digit=="1":
            u,v=cross%n,(v*v-2)%n
        else:
            u,v=(u*u-2)%n,cross%n
    return u%n


def W(x,j,n):
    u,v=1,x-1
    for _ in range(j):
        u,v=v,(x*v-u)%n
    return u%n


def linear(x,y,k,n):
    a,b,c,d=0,1,2,y
    for _ in range(k):
        a,b,c,d=b,(x*b+d-a)%n,d,(y*d-c)%n
    return a%n


def fast(x,y,k,n):
    a,b,c,d,u,v=2,x,2,y,0,1
    for digit in bin(k)[2:]:
        r,s,t=a*b-x,c*d-y,a*v+d*u-1
        if digit=="1":
            a,b,c,d,u,v=r%n,(b*b-2)%n,s%n,(d*d-2)%n,t%n,(b+d)*v%n
        else:
            a,b,c,d,u,v=(a*a-2)%n,r%n,(c*c-2)%n,s%n,(a+c)*u%n,t%n
    return u%n


def pair(n,F,q,t,m,d,u):
    r=D(-2*u*u-2,F//2*q**(t-1),n)
    x,y=D(r,(m+d)//2,n),-D(r,(m-d)//2,n)%n
    v=fast(x,y,q,n)
    left,right=(W(D(r,a,n),q//2,n) for a in (m,d))
    assert v==left*right%n
    assert (D(x,q,n)-D(y,q,n)-(x-y)*v)%n==0
    return left,right,v,(x-y)%n


def identities():
    num=0
    for n in (2,3,4,7,8,9,25,27,35,49,121,125):
        for x in range(n):
            for y in range(n):
                for k in (0,1,2,3,7,9,28,49,65):
                    assert linear(x,y,k,n)==fast(x,y,k,n)
                g=Graph(n)
                assert g.v[g.delta(*g.read((x,y)))]==linear(x,y,7,n)
                num+=1
        for r in range(n):
            for a,b in ((4,3),(11,10),(14,1),(9,9),(21,0)):
                for k in (1,3,7,25,49):
                    h=fast(D(r,a,n),-D(r,b,n),k,n)
                    assert h==W(D(r,a+b,n),k//2,n)*W(D(r,a-b,n),k//2,n)%n
    print("双变量",num)


def sample():
    assert M%2 and all(M%j for j in range(3,isqrt(M)+1,2))
    rng=Random(731)
    counts=Counter()
    for _ in range(192):
        a,_,_=(rng.getrandbits(94) for _ in range(3))
        if a>=N:
            continue
        pt=point(N,a)
        w=z(N,pt)
        b,c,q,den=pair(N,16,7,15,M,M-394,pt[0])
        LN=N
        def good(d):
            x=power(w,d,LN)
            return power(x,L//7,LN)!=(1,0) and power(x,L//2,LN)==(LN-1,0)
        assert (not b)==good(M) and (not c)==good(M-394)
        counts[not b,not c,not den]+=1
        for mode in ("B","C","D","D2"):
            cert=execute(mode,a)[0]
            assert (cert is not None)==(not q if mode!="D2" else (good(M) or good(M-2)))
            if cert is not None:
                assert execute(mode,cert=cert)[0]==cert
                if mode=="D":
                    mid=proj(N,G,a)
                    assert cert==pt+mid
                    assert mul(pt,power(z(N,mid),H,N),N)==proj(N,M,a)
    assert M%7!=0 and (M-2)%7!=0
    for mode in ("E","F0","F"):
        cert=execute(mode)[0]
        assert cert is not None and execute(mode,cert=cert)[0]==cert
        if mode=="F":
            assert cert==scale(proj(N,7*M,0),-1,N)
    for mode,cert in [("B",(0,0)),("B",(N,1)),("C",(-1,)),("C",(0,1)),("D",(1,1,0,0)),("E",(1,))]:
        assert execute(mode,cert=cert)[0] is None
    print("样例",counts,"J",M//gcd(M,M-394))
    # 伪造来源但仍有两个曲线点，直接逐点比对两种合成谓词。
    for a in range(1,20):
        x,y=point(N,a),point(N,21-a)
        t=power(z(N,y),H,N)
        def test(pt):
            w=z(N,pt)
            return power(w,L//2,N)==(N-1,0) and power(w,L//7,N)!=(1,0)
        g1=test(mul(x,t,N))
        g2=test(mul((x[0],-x[1]),t,N))
        assert (execute("D",cert=x+y)[0] is not None)==g1
        assert (execute("D2",cert=x+y)[0] is not None)==(g1 or g2)


def sets():
    for p,F,m,d in [(1567,32,7,1),(727,8,13,7),(727,8,13,11),(14503,8,259,37)]:
        assert p+1==F*7*m
        c=Counter()
        for i in range(p+1):
            u,v=point(p,None if i==p else i)
            l,r,q,h=pair(p,F,7,1,m,d,u)
            c[not l,not r,not h]+=1
            if not i:
                print("固定",p,d,l,r,q,h)
            assert (q==0)==(l==0 or r==0)
            if q==0:
                x=power(z(p,(u,v)),d if r==0 else m,p)
                assert power(x,7*F//2,p)==(p-1,0) and power(x,F,p)!=(1,0)
        J=m//gcd(m,d)
        new=6*(p+1)//(7*J) if J%7==0 else 0
        assert sum(v for (l,r,h),v in c.items() if r and not l)==new
        assert sum(v for (l,r,h),v in c.items() if l)==6*(p+1)//7
        print("集合",p,m,d,c)
        if p==1567:
            # 不限制七部的精确赋值，改用一个合并的 W。
            old=new=weak=merged=0
            for i in range(1<<p.bit_length()):
                if i>=p:
                    continue
                u,_=point(p,i)
                x,y,q,h=pair(p,F,7,1,m,d,u)
                old+=not x
                new+=not q
                weak+=bool(h) and not q
                ok=not W(D(-2*u*u-2,F//2,p),24,p)
                assert ok==(not q)
                merged+=ok
            print("原始字",old,new,weak,merged)


def mixed():
    p,q=8737,727
    n=p*q
    m=(n+1)//56
    def find(p,left):
        for a in range(p):
            if (1-3*a*a)%p==0:
                continue
            u,v=point(p,a)
            l,r,_,_=pair(p,8,7,1,m,3,u)
            if (not l)==left and (not r)!=left:
                return u,v
        raise AssertionError(p)
    def join(x,y):
        return x+p*((y-x)*pow(p,-1,q)%q)
    u,v=map(join,find(p,False),find(q,True))
    l,r,z0,h=pair(n,8,7,1,m,3,u)
    assert (u*u-3*v*v+2)%n==0 and l and r and not z0
    assert (l%q,r%p)==(0,0)
    print("局部分支",n,m,u,v,l,r,h)
    # 模素数平方时，两因子都非零但乘积为零。
    n=q*q
    for x in range(q):
        if not linear(x,x,7,q):
            for j in range(1,4):
                h=fast(x+q*j,x,7,n)
                if h:
                    assert h%q==0 and (D(x+q*j,7,n)-D(x,7,n))%n==0
                    print("弱验重数",q,n,x+q*j,x,h)
                    return
    raise AssertionError("没有临界点")


def compression():
    for q,t,m,P in ((59,1,3017,58),(11,2,6601,120),(5,3,6821,124),(5,2,7,2)):
        C=q**t*m
        n=8*C-1
        assert all(q%i for i in range(2,isqrt(q)+1)) and all(n%i for i in range(2,isqrt(n)+1))
        assert C%P==q**t%P==1 and 49*C<=48*P*q**(2*t)
        v=pair(n,8,q,t,m,m-2,1)
        assert not v[2]
        x=power(z(n,(1,1)),m,n)
        assert power(x,4*q**t,n)==(n-1,0) and power(x,8*q**(t-1),n)!=(1,0)
        print("实际块",n,q,t,m,P,v,n<(48*q**t+1)*(8*q**t-1))


if __name__=="__main__":
    identities()
    sample()
    sets()
    compression()
    mixed()
