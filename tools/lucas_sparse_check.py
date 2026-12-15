"""整数排除、独立二次环幂、恶意字段、重数和自适应阶回归。"""
from random import Random
from math import gcd, isqrt
from lucas_sparse import N, K, M, Sparse, run, worst, shape, bound, external, packet
from lucas_negative_check import point, z, power, prime
from lucas_delta_check import D, W


def local(n,x,e):
    g=Sparse(n)
    try:
        g.verify(x,e,e,e)
        return True
    except ValueError:
        return False


def check_shape():
    n,d,B,p,H,c,R=shape(15,6,3)
    assert (n,d,B,p,H,c,R)==(N,235298,322828856,343,166095446412,46353706,600)
    assert 197**2%p==50 and 197**2<38821<198**2 and gcd(197,14)==1
    assert R**2+R<2*d and 4*(d-R)>R**2
    assert all((1-197**2*t)%p for t in (-1,1))
    for k in range(21,401):
        j=3*k//7
        assert bound(j,k-2*j,4)
    for k in range(100,2001):
        h=isqrt(k-1)+1
        l=h+k%2 if (h%2==0) else h+1-k%2
        j=(k-l)//2
        assert 2*j+l==k and bound(j,l,h)
    print("递推",[(k,min(k-j for j in range((k-1)//2+1)
                        if any(bound(j,k-2*j,h) for h in range(1,isqrt(k)+4))))
                    for k in (15,21,70,200,500,1000)])


def hostile():
    total=accept=repeated=0
    for n in list(range(3,137,2))+[113*113,167*167,113*167,113*9]:
        if not n%7:
            continue
        for e in ([1,2] if n<140 else [1]):
            B=8*7**e
            for x in range(n):
                v=local(n,x,e)
                assert v==(W(D(x,B//14,n),3,n)==0)
                total+=1
                if v:
                    accept+=1
                    assert all(q%B in (1,B-1) for q in range(2,n+1) if n%q==0 and prime(q))
                    repeated+=int(any(n%(i*i)==0 for i in range(2,isqrt(n)+1)))
            assert not any(local(n,t,e) for t in (2,n-2))
    assert repeated>0
    print("任意迹",total,accept,repeated)
    c=run("affine")[0]
    for x,e in [(-1,9),(N,9),(2,9),(N-2,9),(c[0]+1,9),(c[0],8),(c[0],10),(c[0],16)]:
        assert run("random","C",cert=(x,e))[0] is None
    assert run("random",word=N)[1]=="越界"
    for policy in "ABC":
        bits=packet(c,policy)
        assert external(bits,policy)
        for bad in (bits[:-1],bits+"0","2"+bits[1:],"1"*len(bits),bits[:94]+"111"):
            assert not external(bad,policy)
    for a in range(25):
        g=Sparse(25)
        if gcd(1-3*a*a,25)>1:
            try:
                g.unpack(g.read((a,))[0])
            except ValueError:
                continue
            assert False
    g=Sparse(121)
    try:
        g.unpack(g.read((2,))[0])
    except ValueError as exc:
        assert str(exc)=="非单位"
    else:
        assert False


def paths():
    n=N
    root=(-2%n,-1%n)
    assert root==z(n,point(n,0))==z(n,point(n,None))
    for mode in ("base","insert","affine"):
        for k in (3,4,5,15,21,35):
            m=48*7**k+197
            g=Sparse(n)
            assert g.v[g.fixed(mode,k)]==2*power(root,m,n)[0]%n
    for v in range(10):
        s=power(root,7**v,n)
        y=power(s,M,n)
        row=[]
        for policy in "ABC":
            g=Sparse(n)
            x=g.read((2*y[0]%n,))[0]
            try:
                c=g.scan(x,K,6,policy)
            except ValueError as ex:
                assert v>6 and str(ex)==("过早" if v<=8 else "未中")
                row.append(str(ex))
                continue
            assert v<=6
            X,e=c
            assert run("random",policy,cert=c)[0]==c
            a=15-e-v
            assert 0<=a<=6 and X==2*power(y,2*7**a,n)[0]%n
            assert sum(g.bill()[:2])==61-4*v
            row.append(e)
        print("命中层",v,row)
    rng=Random(731)
    yes=0
    for _ in range(192):
        a,_,_=(rng.getrandbits(94) for _ in range(3))
        if a>=N:
            continue
        wt=z(n,point(n,a))
        v=0
        while v<=6 and power(wt,(n+1)//7**(v+1),n)==(1,0):
            v+=1
        for policy in "ABC":
            c,_,b,_=run("random",policy,a)
            assert (c is not None)==(v<=6)
            if c:
                assert external(packet(c,policy),policy)
                X,e=c
                R=8*7**e
                assert sum(b[:2])==159-4*v
                t=power(wt,2*M*7**(15-v-e),n)
                assert 2*t[0]%n==X and power(t,R//2,n)==(n-1,0) and power(t,R//7,n)!=(1,0)
        yes+=int(v<=6)
    count=n-(n+1)//7**7
    print("原始字",yes,count,count/2**94,94*2**94/count)
    for e in (9,10,13,14,15):
        b=run("random","C",cert=(2,e))[2]
        print("外验上界",e,b,worst(b))


def unit_family():
    for k in (12,26,76):
        j=(k-4)//2
        L=16*7**k
        n=L*(L+211)-1
        g=Sparse(n)
        tm=g.fixed("affine",k,True)
        assert g.v[tm]==2*power((-2,-1),L+211,n)[0]%n
        X,e=g.scan(tm,k,j,"C")
        assert e==k-j and local(n,X,e)
        assert X==D(-4,2*(L+211)*7**j,n)
        print("首一族",k,j,e,n.bit_length(),X,sum(g.bill()[:2]),4*e)


if __name__=="__main__":
    check_shape()
    hostile()
    paths()
    unit_family()
