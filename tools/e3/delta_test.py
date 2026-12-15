"""独立对照。真因子只用于检验数学量词，样例复验从公开门重算。"""
from delta_gate import *
from sync_gate import Ring,ONE
from sync_test import negative
from itertools import combinations,product,combinations_with_replacement
from math import prod,lcm,comb
from flint import fmpz
from fractions import Fraction as F
from pathlib import Path
import json

def contrast():
    negative()
    flags={}
    for n in range(7,300,4):
        if fmpz(n).is_prime():continue
        P=(n+1)&-(n+1)
        j=P.bit_length()-1
        h=Hom(n)
        c=next((c for c in range(n) if h.table(c,j)),None)
        if c is None:continue
        ring=Ring(n)
        W=ring.param(c)
        for p,t in split(n-1):
            if n%p==0:continue
            g=h.power(t,(n+1)//P)
            r=ring.mul(ring.mul(t,t),(pow(p,-1,n),0))
            v=ring.power(r,(n+1)//P)
            for s in range(1,j+1):
                assert h.member(g,j,s)==(ring.power(v,P>>s) in
                    [ring.power(W,u*(P>>s)) for u in range(1<<s)])
            if h.member(g,j,j) and ring.power(t,n)!=ring.bar(t):flags.setdefault('比值',(n,c,p))
            if h.member(g,j,1) and not h.member(g,j,j):flags.setdefault('部分',(n,c,p))
    print(flags)
    assert flags=={'部分':(119,5,13),'比值':(299,1,101)}
    n=1530787
    w=format(1,f'0{n.bit_length()}b')
    status,r=verify(n,w,5,5,2,share=False)
    assert status=='合数' and r['gcd']==4 and r['gs']==1
    print('最后普通底',n,r)
    assert verify(n,w+'1'*100,5,5,2)[0]=='拒字段'
    for n in range(7,600,4):
        if fmpz(n).is_prime():continue
        P=(n+1)&-(n+1)
        for c in range(n):
            word=format(c,f'0{n.bit_length()}b')
            for share in (False,True):assert verify(n,word,min(17,n-1),min(13,n-1),1,1,share)[0]!='素数'

def local():
    ps=[p for p in primes(150) if p%4==3]
    hits={}
    total=0
    for x,y,z in combinations_with_replacement(range(2,35),3):
        D=prod(t-1 for t in (x*y,x*z,y*z))-prod(t*t-1 for t in (x,y,z))
        assert 2*D==sum((a-b)**2*(c*c-1) for a,b,c in ((x,y,z),(y,z,x),(z,x,y)))
        assert (D==0)==(x==z) and 0<=D<(y*z)**2
    for x,y,z in sorted(combinations(ps,3),key=prod):
        n=x*y*z
        P=(n+1)&-(n+1)
        if any((v+1)%P for v in (x,y,z)):continue
        total+=1
        G=A=T=U=V=1
        for q in (x,y,z):
            a,b=gcd(n-1,q-1),gcd(n+1,q+1)
            c=gcd(q*q-1,n//q-1)
            assert a==gcd(q-1,n//q-1) and b==gcd(q+1,n//q-1)
            assert a*b==2*lcm(a,b) and 2*c//(a*b) in (1,2) and 2*c%(a*b)==0
            if a*b<2*c:hits.setdefault('重二',(n,x,y,z,q,a,b,c))
            G*=c;A*=q*q-1;T*=n//q-1;U*=a;V*=b
        assert (T-A)%G==0 and U*V<=8*G<=8*(T-A)<8*(y*z)**2
        if V>lcm(*(gcd(n+1,q+1) for q in (x,y,z)))*P**2:
            hits.setdefault('局部最小公倍数',(n,x,y,z,V))
        if U*V>G:hits.setdefault('漏八倍',(n,x,y,z,U*V,G))
    print('三因子',total,hits)
    # n²-1 在每个理想内，但乘积不一定整除。
    for Q in sorted(combinations(ps,5),key=prod):
        n=prod(Q)
        P=(n+1)&-(n+1)
        if any((v+1)%P for v in Q):continue
        G=prod(gcd(q*q-1,n//q-1) for q in Q)
        if (n*n-1)%G:
            print('理想交',Q,n,G,(n*n-1)%G)
            break
    else:raise AssertionError
    for p in [7,11,19,23,31,43,47,59]:
        r=Ring(p)
        ps=[i for i in primes(17) if i!=p and pow(i,p-1,p)==1]
        qs=[(i,t) for i,t in split(17) if i!=p]
        for d in (1,2,4):
            for sign,vals in [(False,ps),(True,[i for i,t in qs])]:
                g={1,p-1} if sign else {1}
                if sign:
                    g={(1,0),(p-1,0)}
                    for i,t in qs:
                        v=r.mul(r.mul(t,t),(pow(i,-1,p),0))
                        g={r.mul(u,r.power(v,k)) for u in g for k in range(p+1)}
                else:
                    for i in ps:g={u*pow(i,k,p)%p for u in g for k in range(p-1)}
                bound=counts(vals,p.bit_length(),d,sign)(p)
                assert bound<=len(g)
                if d==2:print('计数',p,sign,comb(len(vals)+int(p>=4*max(vals)),len(vals)),bound,len(g))

def direct(vals,b,d,sign):
    # 独立逐个方向乘上截断因子。
    a=[1]+[0]*(b*d)
    for p in vals:
        w=(p**d-1).bit_length()
        for i in range(w,len(a)):a[i]+=a[i-w]
        if sign:
            for i in range(len(a)-1,w-1,-1):a[i]+=a[i-w]
    a=list(accumulate(a))
    return lambda t:(1+sign)*a[((t-1)**d).bit_length()-1]

def audit():
    for file in sorted(Path('checkpoints').glob('sample-*.json')):
        d=int(file.stem.split('-')[-1])
        data=json.loads(file.read_text())
        n=data['n']
        b=n.bit_length()
        _,y,z,j=data['plan']
        P=1<<j
        assert (n+1)&-(n+1)==P
        M=(n+1)//P
        assert M%P not in (1,P-1)
        ring=Ring(n)
        w=ring.param(int(data['word'],2))
        assert ring.power(w,P//2)==(n-1,0)
        plain=[p for p in range(2,y+1) if fmpz(p).is_prime()]
        assert all(pow(p,n-1,n)==1 for p in plain)
        qs=dict(split(z))
        assert list(qs)==[p for p in range(5,z+1,4) if fmpz(p).is_prime()]
        for p,x in qs.items():
            assert sum(i*i for i in x)==p
            v=ring.power(ring.mul(ring.mul(x,x),(pow(p,-1,n),0)),M)
            assert ring.power(w,ring.log(w,v,j))==v
            if p<=y:assert ring.power(x,n)==ring.bar(x)
        u,v=direct(plain,b,d,False),direct(qs,b,d,True)
        lo=max(y+1,P-1)
        assert P**4*v(n)*lo**5>n*(lo+1)**5
        L=lo
        while L<=n//lo:
            assert u(L)*v(L)>2*(min(n//lo,2*L-1)-1)
            if L*L<=n:
                R=min(2*L-1,isqrt(n))
                assert u(L*L)>=R or v(L*L)>R+1
            L*=2
        X=data['results'][0]['X']
        Z=P*P*v(n)
        assert X%P==P-1 and (X+P)**3>n or X%P==P-1 and Z*u(n)*(X+P)**2>=8*n*n
        assert X<lo or Z*u(-(-n//X))>=4*n*X*(X+1)
        print('独立复验',file,b,len(plain),len(qs),flush=True)
    for a in range(1,1000):
        for n in [a**3-1,a**3,a**3+1]:
            assert cube(n)**3<=n<(cube(n)+1)**3
        for n in [a*a-1,a*a,a*a+1]:
            assert isqrt(n)**2<=n<(isqrt(n)+1)**2

def support():
    for h in range(1,7):
        for t in range(h+1):
            for l in range(5):
                S={(i,j) for j in range(h+1) for i in range(l+min(j,t)+1)}
                for U in [{(0,0),(2,1),(3,2)},{(1,0),(0,2)},{(0,0),(1,2),(2,4)}]:
                    m=max(i for i,j in U);q=max(j for i,j in U);d=max(i-j for i,j in U)
                    a={(i,j) for i,j in S if all((i+x,j+y) in S for x,y in U)}
                    b={(i,j) for j in range(h-q+1) for i in range(1+min(l-d+j,l+t-m))}
                    assert a==b and len(S-a)==len(S)-len(b)
if __name__=='__main__':
    local()
    contrast()
    support()
    audit()
