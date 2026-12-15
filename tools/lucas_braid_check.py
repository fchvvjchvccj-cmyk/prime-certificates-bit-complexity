"""独立核对双迹、恶意方向、重数和短字。"""
from math import gcd
from collections import Counter
from lucas_braid import Braid,params,call,price
from lucas_negative_check import prime,z,point,power
from lucas_delta_check import D,linear


def independent(n,e,x,y,a,c):
    R=8*7**(e-1)
    U,V=D(x,c*R,n),D(y,a*R,n)
    return U,V,linear(U,-V,7,n),(D(U,7,n)**2-4)%n


def audit():
    bad=[]
    hits=Counter()
    for q in range(3,145,2):
        if q==7 or not prime(q):
            continue
        # 本段查局部门，允许幂前系数均为一。
        tab=[D(i,8,q) for i in range(q)]
        for U in set(tab):
            for V in set(tab):
                if linear(U,-V,7,q):
                    continue
                H=(D(U,7,q)**2-4)%q
                assert (q*q-1)%112==0
                if H:
                    assert q%112 in (1,111)
                r=(U*U+V*V-4)%q
                s=U*V%q
                h=(s*s-s-r-2)%q
                hits[bool(H),bool(h)]+=1
                if h and q%112 not in (1,111):
                    bad.append((q,tab.index(U),tab.index(V),U,V,h))
    print("局部命中",hits,"余式漏洞",bad[:2])
    assert bad
    for q in range(3,70,2):
        if not prime(q) or q==7:
            continue
        n=q*q
        for x in range(q):
            for y in range(q):
                u,v,r,h=independent(n,1,x,y,1,1)
                if not r and h and h%q==0:
                    print("幂零保护",q,x,y,u,v,h)
                    return
    print("小范围未遇幂零保护")


def lift():
    # 从模素数的退化点提升，独立变动高位。
    q=113
    n=q**3
    g=next(t for t in range(2,q) if pow(t,56,q)!=1 and pow(t,16,q)!=1)
    t=pow(g,q*q,n)
    y=1+q
    x=t*pow(y,-1,n)%n
    X,Y=[(s+pow(s,-1,n))%n for s in (x,y)]
    u,v,r,h=independent(n,1,X,Y,1,1)
    assert not r and h and h%q==0 and h*h%n==0
    print("幂零保护",n,X,Y,u,v,h)
    for q in (17,41,113):
        n=q*q
        for x in range(q):
            for y in range(q):
                u,v,r,h=independent(q,1,x,y,1,1)
                if r or h:
                    continue
                for a in range(q):
                    u,v,r,h=independent(n,1,x+q*a,y,1,1)
                    if not r and h:
                        print("提升",q,x+q*a,y,u,v,r,h)
                        return


def short_pair(q):
    assert q%12==11 and prime(q)
    r=pow(3,(q+1)//4,q)
    a,b,x,y=q,r,0,1
    while b*b>q:
        t=a//b
        a,b,x,y=b,a-t*b,y,x-t*y
    assert abs(b*b-3*y*y) in (q,2*q) and y*y<q and (b-y*r)%q==0
    return b,y


def path(k,unit,T,w,vmax):
    n,j,a,c=params(k,unit)
    g=Braid(n)
    i,=g.read((T,))
    lo=k-1-vmax
    t=g.lane(i,lo+k,{j-vmax,k+j-vmax,lo,k+lo})
    left,right=t[lo],t[k+lo]
    for r in range(vmax+1):
        U=g.power(left,8*c)
        V=g.power(right,8*a)
        if g.end(U,V,True)=="过":
            data=g.emit((t[j-vmax],t[k+j-vmax]))
            exp=k-j+r
            assert Braid(n).verify_pair(k,j-r,a,c,"B",data)=="过"
            assert independent(n,exp,*data,a,c)[2]==0
            assert power(w,(n+1)//7**(vmax-r+1),n)!=(1,0)
            return vmax-r,price(g)
        if r<vmax:
            left,right=g.seven4(left),g.seven4(right)
    return -1,price(g)


def examples():
    for k,unit in [(15,False),(12,True),(26,True),(35,False),(48,False),(76,True),(76,False)]:
        n,j,a,c=params(k,unit)
        w=(-2%n,-1%n)
        X,Y=(2*power(w,7**i,n)[0]%n for i in (j,k+j))
        U,V,Q,H=independent(n,k-j,X,Y,a,c)
        assert (Q==0 and H!=0)==bool(call(k,unit,"B")[0])
        assert X==D(-4,7**j,n) and Y==D(-4,7**(k+j),n)
        print("核对",k,unit,Q,H) if k==15 else print("核对",k,unit,Q==0,H!=0)
        for mode in "BC":
            assert call(k,unit,mode,cert=(n,n))[0] is None
            assert call(k,unit,mode,cert=(X,Y,1))[0] is None
        if k not in (15,35):
            continue
        hist=Counter()
        for q in range(11,3000,12):
            if not prime(q):
                continue
            u,v=short_pair(q)
            w=z(n,point(n,v*pow(u,-1,n)%n))
            T=2*w[0]%n
            idx,_=path(k,unit,T,w,2)
            h=0
            while h<=2 and power(w,(n+1)//7**(h+1),n)==(1,0):
                h+=1
            assert idx==(h if h<=2 and power(w,16*7**k,n)!=(1,0) else -1)
            hist[idx]+=1
        print("短素数",k,hist)


def exhaustive():
    # 有限域中任选范数一生成元的奇幂，穷举方向和保护条件。
    for p in (p for p in range(111,6000,112) if p%3==1 and p%32==15 and prime(p)):
        k=0
        m=(p+1)//16
        while m%7==0:
            k+=1
            m//=7
        if not k or p+1!=16*7**k*m:
            continue
        a,c=1,m-7**k
        if c<0 or gcd(m,7*c)!=1:
            continue
        assert gcd(m,7*c)==1
        tally=0
        for t in [None]+list(range(p)):
            w=z(p,point(p,t))
            T=2*w[0]%p
            u,v,Q,H=independent(p,k,T,D(T,7**k,p),a,c)
            test=not Q and bool(H)
            assert test==(power(w,(p+1)//7,p)!=(1,0) and power(w,16*7**k,p)!=(1,0))
            tally+=test
        print("射影穷举",p,k,m,tally)


def malicious():
    n,j,a,c=params(15,False)
    for i in range(256):
        w=z(n,point(n,i))
        v=0
        while v<2 and power(w,(n+1)//7**(v+1),n)==(1,0):
            v+=1
        hit=v<2 and power(w,16*7**15,n)!=(1,0)
        for mode in ("D","G"):
            pair,h,_,_=call(15,False,mode,i)
            assert bool(pair)==hit
            if pair:
                assert h==v and pair==tuple(2*power(w,7**t,n)[0]%n for t in (j-v,15+j-v))
                assert independent(n,9,*pair,a,c)[2]==0
    for mode in ("B","C","D","E","F","G"):
        width=1 if mode=="C" else 2
        for field in ((n,)*width,(-1,)*width,(),(0,0,0),(2,)*width,(n-2,)*width):
            assert call(15,False,mode,cert=field)[0] is None
    assert call(15,False,"G",n)[1]=="越界"
    try:
        Braid(121).seed(2)
    except ValueError as exc:
        assert str(exc)=="非单位"
    else:
        assert False
    # 原族更大窗口的固定入口会漏掉赋值一。
    assert call(35,False,"B")[0] is None
    assert call(35,False,"G",0)[1]==1
    for mode in ("E","F"):
        v=call(76,False,mode)[0]
        assert call(76,False,mode,cert=v)[0]==v
    print("两百五十六字独立核对、非单位和坏包通过")


if __name__=="__main__":
    malicious()
    audit()
    lift()
    examples()
    exhaustive()
