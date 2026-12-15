"""小域穷举、等赋值、迟拒与仿射扫描回归。"""
from race_ratio import *
from collections import Counter
from itertools import product
from pathlib import Path

def prime(n):
    return n>1 and all(n%j for j in range(2,isqrt(n)+1))

def scan():
    cases=Counter()
    target={}
    for u,v in product(range(1,18,2),repeat=2):
        if gcd(u,v)>1 or u*v>17:continue
        for a in range(1,7):
            for g in range(1,18,2):
                d=(1<<a)*g
                for j in range(17):
                    p=1+u*d
                    q=1+(d*v<<j)
                    c=p*q
                    cases["unequal" if j else "equal"]+=1
                    if p==q:cases["square"]+=1
                    old=recover(c,17)
                    if not j or 8*a>=c.bit_length()-1:assert tuple(sorted((p,q))) in old
                    best=affine(c,17)
                    assert best and best[1]<=max(p,q)
                    if prime(max(p,q)):assert best[1]==max(p,q)
                    if not old:target.setdefault("weak",(p,q,c,j,a))
    for n in range(1,3000,2):
        candidates=[]
        for p in range(3,isqrt(n)+1,2):
            if n%p:continue
            q=n//p
            x,y=p-1,q-1
            x//=x&-x
            y//=y&-y
            if x*y<=17*gcd(x,y)**2:candidates.append((p,q))
        assert affine(n,17)==(candidates[-1] if candidates else None)
    print("scan",cases,target)

def scalar():
    hits=Counter()
    ex={}
    for q in range(3,42,2):
        if not prime(q):continue
        for p in range(1,q+1):
            for F in (2,4,8,16):
                n=1+F*p*q
                true=prime(n)
                good=0
                for X in range(n):
                    ok=signed(n,F,p,q,X)
                    if ok:assert true
                    good+=ok
                    if F==2:
                        valid=X!=1 and pow(X,q,n)==1
                        if valid:assert true
                        hits["scalar"]+=valid
                    if not true and pow(X,F//2,n)==n-1:
                        ex.setdefault("missing_diff",(n,p,q,F,X))
                if true:assert good==F//2*(q-1)
                hits["signed_tests"]+=n
                hits["signed"]+=good
                hits["inputs"]+=1
                hits["repeat"]+=any(n%(l*l)==0 for l in range(2,isqrt(n)+1))
    assert pow(4,3,9)==1 and 4%3==1
    assert pow(2,9,73)==1 and pow(2,3,73)!=1
    for q in range(3,100,2):
        if prime(q):continue
        for p in range(1,q+1):
            n=2*p*q+1
            if prime(n):continue
            w=next((w for w in range(2,n) if pow(w,q,n)==1),None)
            if w:ex.setdefault("no_q_cert",(n,p,q,w))
    for q in range(3,100,2):
        if not prime(q):continue
        for p in range(1,q+1):
            n=2*p*q+1
            if not prime(n):continue
            for b in (2,3,5):
                if pow(b,2*p,n)==1:ex.setdefault("fails"+str(b),(n,p,q))
    print("local",hits,ex)

def small():
    hits=Counter()
    ex={}
    for x in range(376,5000000,504):
        p=x+1
        q=3*x+1
        n=2*p*q+1
        if not prime(q):continue
        H=x&-x
        assert pow(2,2*p,n)!=0
        hits["eligible_q"]+=1
        if x%5==2:
            assert shape(n)==(p,q,H)
            z=pow(5,3*x//H,q)
            assert pow(z,H//2,q)==q-1
        if x>220000:continue
        if prime(n):
            hits["prime"]+=1
            for b in (2,3,5):
                if pow(b,2*p,n)==1:ex.setdefault("bad"+str(b),(x,n))
        elif x%5==2 and 3*x//H<H*(H-1):
            ex.setdefault("late",(n,p,q,H))
            w=pow(2,2*p,n)
            assert w>1 and qgate(q,H,z,[]) and not verify(n,encode(n,z,w),[])
            hits["late"]+=1
    for q in range(3,2000,2):
        H=(q-1)&(1-q)
        if (q-1)//H>=H*(H-1):continue
        for z in range(q):
            ok=qgate(q,H,z,[])
            if ok:assert prime(q)
            hits["aux"]+=ok
    print("small",hits,ex)
    for i in Path("../checkpoints").glob("n-*-*"):
        n=int(i.read_text())
        p,q,H=shape(n)
        assert affine(p*q,3)==(p,q)
        assert n%504==11 and n%5==3
        for b in [2,3,5,q+1]:
            assert generator(n,b)==encode(n,pow(5,(q-1)//H,q),pow(b,2*p,n))
        assert pow(q+1,2*p,n)*pow(2,p,n)%n==n-1
        print(i.name,"fixed",[pow(b,2*p,n)!=1 for b in [2,3,5,q+1]])
    assert not any(shape(i) for i in range(100))
if __name__=="__main__":
    scan()
    scalar()
    small()
