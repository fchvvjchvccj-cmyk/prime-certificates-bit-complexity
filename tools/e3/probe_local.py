"""局部环面、CRT 分裂、移位多点、长短门与压缩字段负面回归。"""
from probe import *
from itertools import combinations,product
from fractions import Fraction as F
from signed_test import verify as old,check

def counts(M,B,d):
    h=B*d//4
    return [x for x in range(M) if dick(x,h,M)==0]

def torus(l,s):
    # 二次扩域写成 a+b√t，按非平方 t 参数化范数一环面。
    t=next(x for x in range(2,l) if pow(x,(l-1)//2,l)==l-1)
    if s==1:group=[(i,0) for i in range(1,l)]
    else:
        group=[(l-1,0)]
        for i in range(l):
            u=pow(1-t*i*i,-1,l)
            group.append(((1+t*i*i)*u%l,2*i*u%l))
    assert len(set(group))==l-s
    def mul(x,y):return ((x[0]*y[0]+t*x[1]*y[1])%l,(x[0]*y[1]+x[1]*y[0])%l)
    for g in group:
        x=(1,0)
        powers=[]
        for _ in range(l-s):
            powers.append(x)
            x=mul(x,g)
            if x==(1,0):break
        if len(powers)==l-s:
            return [(x[0]+powers[-i][0])%l for i,x in enumerate(powers)]
    raise AssertionError

def local():
    groups=patterns=0
    for l in [7,17,23,31,41,47,73,79,89,97,103,113,127,137,193,241,257,337,401]:
        s=1 if l%4==1 else -1
        trace=torus(l,s)
        for B,d in product([8,16,32],[1,3,5,15,45]):
            if d%l==0:continue
            a=counts(l,B,d)
            if (l-s)%B:
                assert not a
                continue
            y=(l-s)//B
            L=y//gcd(y,d)
            cover=Counter(trace[(L+2*L*j)%(l-s)] for j in range(l-s))
            assert set(a)==set(cover) and set(cover.values())=={4*L}
            assert len(a)==B//4*gcd(d,y)
            groups+=1
            for j in range(1,B.bit_length()-2):
                layer=Counter(dick(x,B*d//(4*2**j),l) for x in a)
                assert len(layer)==2**j and len(set(layer.values()))==1
            if l<60:
                assert len(counts(l*l,B,d))==len(a)
            if l<41:continue
            for k in range(1,6):
                for inds in combinations(range(6),k):
                    n=sum(all((z+5*i)%l in cover for i in inds) for z in range(l))
                    assert (F(n,l)-F(len(a),l)**k)**2*l<=25*k*k
                    patterns+=1
    print("覆盖与移位",groups,patterns)
    for M,B,d in [(7,8,1),(77,8,1),(7*23,8,3),(7*7*23,8,3),(7*23*31,8,3),
                  (17*41,8,1),(17*41,8,5),(31*127,8,1),(17*31*41,16,5)]:
        a=counts(M,B,d)
        freq=Counter(gcd(dick(t,B*d//4,M),M) for t in range(M))
        print("块",M,B,d,len(a),len(freq),freq[1])
        if M==77:assert not a and freq[7]==22
        if a:
            roots=Counter(dick(t,B*d//8,M) for t in a)
            assert all((x*x-2)%M==0 for x in roots)
            r=len(fmpz(M).factor())
            assert len(roots)==2**r and len(set(roots.values()))==1
            bad=sum(1 for x,y in product(roots,repeat=2) if gcd(x-y,M) in (1,M))
            assert bad==2*len(roots)
    assert gcd(623,77)==7
    assert dick(25,11,617)==381 and gates(617,7,-1,25,Counter())
    assert verify(617,pack(617,7,25))
    assert gates(5459,13,1,8190,Counter()) and not verify(5459,pack(5459,13,0))
    for n,M,p in [(617,77,7),(5459,1365,13)]:
        P,_,_=shape(n)
        for t in range(n):
            w=dick(t,M//p,n)
            if not dick(w,P*p//4,n):
                assert (dick(w,p,n)!=w)==bool(dick(w,P//4,n))
    # 旧长门枚举无通过者，另验已知短门实际反例。
    for n,t,H,both,z,k,r,s in [(253,115,0,False,-4,1,-1,-2),
                                (5459,8190,0,True,-4,-3,-1,2),
                                (18871,13,311,False,8,-1,-2,3)]:
        P,M,eps=shape(n)
        word=format(t,f"0{n.bit_length()}b")
        aux=format(H,f"0{M.bit_length()}b")
        assert old(n,word)==both and old(n,word+aux,True)
        assert check(z,k,r,s)[0]==n
        assert any(n%i==0 for i in range(2,isqrt(n)+1))
    for args in [(5459,13,8190),(617,9,25),(617,7,32),(617,5,0)]:
        try:pack(*args)
        except ValueError:continue
        raise AssertionError
    print("反例与解码通过")

if __name__=="__main__":local()
