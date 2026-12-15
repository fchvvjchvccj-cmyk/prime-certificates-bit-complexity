"""有符号分解、实际零进位格、严格字边界、局部计数与同源筛选回归。"""
from math import gcd,isqrt,prod,comb
from random import Random
from flint import fmpz,fmpz_mat,fmpz_poly
from collections import Counter

def D(t,k,n):
    x,y=2,t%n
    for a in bin(k)[2:]:
        z=(x*y-t)%n
        x,y=((x*x-2)%n,z) if a=="0" else (z,(y*y-2)%n)
    return x

def shape(n):
    assert n>5 and n%2
    a=1 if n%4==1 else -1
    P=(n-a)&-(n-a)
    M=(n-a)//P
    b=1 if M%P==1 else -1
    if M<=1 or M%P!=b%P:
        raise ValueError
    return P,M,a,b

def verify(n,bits,short=False):
    try:
        P,M,a,b=shape(n)
    except (AssertionError,ValueError):
        return False
    d=n.bit_length()
    if not isinstance(bits,str) or set(bits)-set("01") or len(bits)!=d+(M.bit_length() if short else 0):
        return False
    t=int(bits[:d],2)
    if short:
        H=int(bits[d:],2)
        if H>=M or D(H,P//4,M): return False
    elif D(t,(M-b)//4,M): return False
    return D(t,M,n)!=t%n and not D(t,P*M//4,n)

def check(z,k,r,s):
    E=1+z*k
    F,G=1+z*E*r,1+z*E*s
    N=F*G
    C=(N-1)//z
    t=(C-1)//z
    l=(r+s-1)//z
    n=abs(N)
    P,M,a,b=shape(n)
    assert (N,z,C)==(a*n,a*b*P,b*M)
    assert r+s==1+z*l and t==k+E*l+E*E*r*s and M%E==0
    assert 1<abs(F)<n and 1<abs(G)<n
    if not l:
        assert (k-t)%(E*E)==0
        assert isqrt(1-4*((t-k)//(E*E)))==abs(r-s)
    return n,M,t,a,b

def zero(n,d,num):
    P,M,a,b=shape(n)
    j=P.bit_length()-1
    z=a*b*P
    t=(b*M-1)//z
    out=set()
    for col in range(num):
        lo=151*col*j
        hi=lo+151*j
        den=100*num
        e=[-(-((i-d)*(lo if i<d else hi))//den) for i in range(2*d+1)]
        W=[1<<(v-min(e)) for v in e]
        B=fmpz_mat([[M**max(d-2*i,0)*comb(i,h)*(-t)**(i-h)*W[h] if h<=i else 0
                     for h in range(len(W))] for i in range(len(W))])
        assert B.det()==M**sum(max(d-2*i,0) for i in range(len(W)))*prod(W)
        L,A=B.lll(transform=True,delta=.99,eta=.501)
        assert A*B==L
        assert sum(abs(int(L[0,h])) for h in range(len(W)))*2**20 < P**d*2**(-min(e))*(2**20-1)
        Q=fmpz_poly([L[0,h]//w for h,w in enumerate(W)])
        for x,_ in Q.roots():
            x=int(x)
            E=1+z*x
            if not x or M%E or (t-x)%(E*E): continue
            m=1-4*((t-x)//(E*E))
            if m<0 or isqrt(m)**2!=m or not m%2:continue
            r=(1-isqrt(m))//2
            F,G=1+z*E*r,1+z*E*(1-r)
            if F*G==a*n and min(abs(F),abs(G))>1:out.add(x)
    return sorted(out)

def rho(M,b):
    B=(M-b)&-(M-b)
    d=(M-b)//B
    total=1
    for p,c in fmpz(M).factor():
        p=int(p)
        s=1 if p%4==1 else -1
        if (p-s)%B: return 0
        total*=B//4*gcd(d,(p-s)//B)
    return total

def small():
    assert check(4,1,1,4)[:3]==(1701,425,106)
    assert check(4,1,-1,2)[:3]==(779,195,-49)
    assert check(4,-1,-1,2)[:3]==(299,75,-19)
    signs={}
    for z in (4,-4):
        for k in (-1,1):
            for r,s in [(1,4),(-1,-2),(-1,2),(-99,104)]:
                n,M,t,a,b=check(z,k,r,s)
                signs.setdefault((a,b),n)
    assert len(signs)==4
    print("四向",signs)
    assert verify(5459,format(8190,"013b"))
    assert check(-4,-3,-1,2)==(5459,1365,-341,-1,1)
    print("三门合数",D(8190,1365,5459),8190%5459,D(8190,341,1365))
    assert verify(19,"11001") and verify(19,"11001000",True)
    for word in ["1100","110010","11001x","-1001","00010","10001","100000"]:
        assert not verify(19,word)
    assert not verify(19,"11001101",True)
    assert not verify(19,"110010000",True)
    assert not verify(19,"11001001",True)
    assert D(25,5,19)==0 and D(25,1,5)==0
    print("19",D(25,5,19),D(25,1,5))
    ct=Counter()
    for M in range(3,1500,2):
        b=1 if M%4==1 else -1
        a=(M-b)//4
        hits=[t for t in range(M) if D(t,a,M)==0]
        assert len(hits)==rho(M,b)
        if hits and any(c>1 for p,c in fmpz(M).factor()):
            ct["重复命中"]+=1
        ct["模数"]+=1
        for t in hits:
            assert D(D(t,a,M),1,M)==0
    assert rho(27,-1)==1
    for p in range(7,1300,2):
        if not fmpz(p).is_prime(): continue
        a=1 if p%4==1 else -1
        P=(p-a)&-(p-a)
        M=(p-a)//P
        if M<=1 or M%P not in (1,P-1):continue
        b=1 if M%P==1 else -1
        keep=bad=0
        for t in range(p):
            top=not D(t,(p-a)//4,p)
            assert top==(jac(t+2,p)==-1 and jac(t-2,p)==-a)
            if not top:continue
            if D(t,M,p)==t: bad+=1
            else:keep+=1
        assert (keep,bad)==(P*(M-1)//4,P//4)
        for t in range(M):
            H=D(t,(M-b)//P,M)
            assert D(H,P//4,M)==D(t,(M-b)//4,M)
        ct["主素数"]+=1
    for n in range(7,1100,2):
        if fmpz(n).is_prime():continue
        try:P,M,a,b=shape(n)
        except ValueError:continue
        for t in range(1<<n.bit_length()):
            if verify(n,format(t,"0%db"%n.bit_length())):
                assert any(M%e==0 and e%P in (1,P-1) and
                           any(int(q)%(P*e) in (1,P*e-1) for q,_ in fmpz(n).factor())
                           for e in range(2,M+1))
                ct["合数过门"]+=1
    print(ct)

def jac(t,p):
    return int(fmpz(t).jacobi(p))

def sample(j,a,b,N=2048):
    P=1<<j
    r=Random(5000+j+11*a+b)
    while True:
        M=P*r.randrange(P*P,2*P*P)+b
        n=P*M+a
        if fmpz(M).is_prime() and fmpz(n).is_prime():break
    d=n.bit_length()
    L=d//32
    cnt=Counter()
    for _ in range(N):
        z=r.getrandbits(d)
        for i in range(L):
            t=z+5*i
            if t>=1<<d:break
            cnt["位置"]+=1
            if jac(t+2,n)==-1 and jac(t-2,n)==-a and jac(t+2,M)==-1 and jac(t-2,M)==-b:
                cnt["首位"]+=i==0
                ok=verify(n,format(t,"0%db"%d))
                cnt["成功"]+=ok
                assert ok or D(t,M,n)==t%n
                break
    print(a,b,n,M,d,L,N,cnt,flush=True)

if __name__=="__main__":
    small()
    for k in [1,-(2**100+7),2**190+41]:
        n,M,t,a,b=check(2**128,k,-1,2)
        assert n.bit_length()<=895
        found=zero(n,6,6)
        assert k in found
        print("格",n.bit_length(),found,flush=True)
    for a in [1,-1]:
        for b in [1,-1]:
            sample(64,a,b)
