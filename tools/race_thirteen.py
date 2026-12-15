"""固定十三次导体，整数恒等式、主检、辅助证据与独立对照。"""
from flint import fmpz_poly as Z, fmpz as I
from math import gcd, prod
import sys

T = Z([0,1])
D = [Z([2]), T]
for i in range(2,14):
    D.append(T*D[-1]-D[-2])
G = 1+sum(D[1:7])
Y = T*T-4
def coord(a):
    return [int(x) for x in (a%G).coeffs()]
def rem(a,n):
    return Z([x%n for x in coord(a)])
def power(x,k,n):
    z=Z([1])
    for i in bin(k)[2:]:
        z=rem(z*z,n)
        if i=="1":
            z=rem(z*x,n)
    return z

def identities():
    assert G==Z([-1,3,6,-4,-5,1,1])
    t=[D[j]%G for j in [1,2,4,5,3,6]]
    y=[(x*x-4)%G for x in t]
    for i in range(6):
        assert (y[i]*t[i]**2-y[(i+1)%6])%G==0
    A,B=prod(y[::2])%G,prod(y[1::2])%G
    W=[y[i]*y[i+3]%G for i in range(3)]
    R=[D[5]+D[1],D[3]+D[2],D[6]+D[4]]
    ds=[B**2-A**2,W[0]**3-W[1]**3,y[4]*y[3]-y[1]*y[0]]
    for a in [prod(t),prod(y),A+B,(A-B)**2,*W,*ds]:
        print(coord(a),gcd(*coord(a)),int(G.resultant(a%G)))
    assert (prod(t)+1)%G==0 and (A*B-13)%G==0
    assert (A+B+13)%G==0 and ((A-B)**2-117)%G==0
    assert all((w**3-13*w**2+26*w-13)%G==0 for w in W)
    assert (ds[1]-13*(8*R[0]-29*R[1]+21*R[2]))%G==0
    assert (ds[2]-3-sum(a*D[i+1] for i,a in enumerate([3,4,2,6,3])))%G==0
    assert coord(ds[2])==[7,12,-20,-13,6,3]

def params(n):
    P=(n-1)&(1-n)
    return P,((n+1)//2,(n*n+n+1)//3,n*n-n+1),(P//2,P,P)
def maincheck(n):
    return power(Y,(n-1)//2,n)==T
def project(c,h,a):
    z=pow(a,(c-1)//h,c)
    return z,pow(z,h//2,c)==c-1

# 此处以后仅供独立真值审计，主检、投影不得调用。
def factors(n):
    return [(int(p),e) for p,e in I(n).factor()]
def actual(q):
    d=q**6-1
    for l,k in factors(d):
        for _ in range(k):
            if power(Y,d//l,q)!=1:
                break
            d//=l
    return d

def audit(limit):
    total=[0]*7
    hit=[0]*3
    comp=[0]*3
    roots=[0]*6
    ex={}
    for q in range(5,500):
        if q==13 or not I(q).is_prime():
            continue
        j=next(i for i in range(6) if q%13 in (2**i%13,-2**i%13))
        roots[j]+=1
        assert power(T,q,q)==rem(D[[1,2,4,5,3,6][j]],q)
        assert power(Y,q,q)==rem(D[[1,2,4,5,3,6][j]]**2-4,q)
        assert not maincheck(q*q)
        assert not maincheck(q*q*q)
    for n in range(145,limit+1,156):
        assert n%13==2 and n%12==1
        P,C,H=params(n)
        assert gcd(C[0],C[1])==gcd(C[1],C[2])==gcd(C[0],C[2])==1
        m=maincheck(n)
        prime=bool(I(n).is_prime())
        total[prime]+=1
        if not prime:
            total[6]+=any(k>1 for _,k in factors(n))
            if m: ex.setdefault("composite",(n,factors(n)))
            total[2]+=m
            continue
        assert m
        d=actual(n)
        Q=n**6-1
        E=[d//gcd(d,Q//c) for c in C]
        assert d%(2*P*prod(E))==0 and all(e>1 and c%e==0 for e,c in zip(E,C))
        if d!=Q: ex.setdefault("proper",(n,d,Q,E,C))
        if n%5==3: total[3]+=1
        allpass=True
        for i,(a,h,c,e) in enumerate(zip((13,13,5),H,C,E)):
            z,ok=project(c,h,a)
            if e<c: ex.setdefault("hidden"+str(i),(n,e,c))
            if I(c).is_prime() and (i<2 or n%5==3): assert ok
            if ok:
                hit[i]+=1
                if not I(c).is_prime():
                    comp[i]+=1
                    ex.setdefault("comp"+str(i),(n,c,h,z,factors(c)))
            else:
                allpass=False
                if n%5==3: ex.setdefault("fail"+str(i),(n,c,h,factors(c)))
        if allpass:
            total[4]+=1
            total[5]+=n%5==3
            ex.setdefault("pass",(n,P,C,E))
            if P**64>=n**11 and n%5==3:ex.setdefault("full",(n,P,C,E))
    print("roots",roots,"totals",total,"hits",hit,"composite_aux",comp)
    for k,v in ex.items(): print(k,v)
if __name__=="__main__":
    identities()
    audit(int(sys.argv[1]))
