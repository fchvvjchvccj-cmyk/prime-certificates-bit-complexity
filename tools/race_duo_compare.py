"""隔离复现协作版的数学定义。只能在新方案完成盲验后另外运行。"""
from pathlib import Path
from random import Random
from flint import fmpz
from collections import Counter

def bench(n):
    a=n-1
    b=n+1
    counts=Counter()
    def times(x,y):
        counts["products"]+=1
        return x*y%n
    def factors(t):
        d={int(p):e for p,e in fmpz(t).factor()}
        u=1
        for p,e in d.items():
            assert fmpz(p).is_prime()
            u*=p**e
        assert u==t
        return d
    F=factors(a)
    H=factors(b)
    def exponent(x,j):
        z=x
        for i in bin(j)[3:]:
            z=times(z,z)
            if i=="1":z=times(z,x)
        return z
    def trace(x,j):
        r,s=x,times(x,x)-2
        for i in bin(j)[3:]:
            t=times(r,s)-x
            if i=="0":r,s=times(r,r)-2,t
            else:r,s=t,times(s,s)-2
        return r%n
    def mat(A,B):
        return [[sum(times(A[i][k],B[k][j]) for k in range(2))%n for j in range(2)] for i in range(2)]
    def swing(x,y,z,j):
        if j==1:return z
        A=[[y,-1],[1,0]]
        T=A
        for i in bin(j-1)[3:]:
            T=mat(T,T)
            if i=="1":T=mat(T,A)
        return (times(T[0][0],z)+times(T[0][1],x))%n
    def produce(x,y,s,u):
        A=1
        for l,e in F.items():
            if exponent(x,a//l)!=1:A*=l**e
        p=times(exponent(x,a//A),exponent(y,A))
        den=(times(u,u)+times(s,u)+1)%n
        if not den:return None
        counts["inv"]+=1
        iv=pow(den,-1,n)
        ss=times(s,s)
        if ss==4 or times(den,iv)!=1:return None
        t=(2+times(ss-4,iv))%n
        c=(s+times(s+u,t-2))%n
        B=1
        for l,e in H.items():
            if trace(s,b//l)!=2:B*=l**e
        return p,swing(trace(t,B),s,swing(s,t,c,B),b//B)
    def check(p,t):
        if exponent(p,a)!=1 or trace(t,b)!=2:return False
        V=[exponent(p,a//l)-1 for l in F]+[trace(t,b//l)-2 for l in H]
        q=V[0]
        for z in V[1:]:q=times(q,z)
        return exponent(q,1<<(n.bit_length()-1).bit_length())!=0
    rng=Random(20261214)
    b0=n.bit_length()
    lost=Counter()
    for j in range(100000):
        word=[rng.getrandbits(b0) for i in range(4)]
        if max(word)>=n:continue
        counts.clear()
        data=produce(*word)
        make=counts.copy()
        counts.clear()
        if data and check(*data):
            print("ef",b0,"labels",len(F),len(H),"draws",j+1,"earlier",lost,
                  "make",make,"check",counts,"total",lost["products"]+make["products"]+2*counts["products"],flush=True)
            return
        lost+=make+counts
    raise ValueError(n)

if __name__=="__main__":
    bench(911)
    bench(int(Path('../checkpoints/duo-32').read_text()))
