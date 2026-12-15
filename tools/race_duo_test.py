"""小范围反例、消元、多块与真实分支的独立复验。"""
from race_duo_digit import *
from race_duo_joint import packing,general
from itertools import product,combinations
from collections import Counter

def prime(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))
def test():
    z=Counter()
    for N in range(2,251):
        div=[i for i in range(2,N+1) if N%i==0]
        for S in combinations(div, min(3,len(div))):
            profile=[(i,next(r for r in div if i%r==0)) for i in S]
            a=packing(N,profile)
            exact=min(e for e in div if all((N//B)%e!=0 for B in S))
            assert a<=exact
            z["profiles"]+=1
    assert packing(30,[(6,2),(10,2),(15,3)])==6
    assert packing(15,[(3,3),(3,3)])==3
    assert packing(27,[(3,3)])==27
    for M in [4,8,16,32,64,128]:
        for j,k,w in product(range(1,8),range(1,5),range(1,12,2)):
            f=1+M*j
            n=(1+2*M*f*k)*(f*(2+M*w)-1)
            assert not screen(n,M)
            z["constructed"]+=1
    for n in range(5,26000,4):
        if not (h:=front(n)):continue
        M,R,D,m=h
        for d,a in product(range(1,7),range(1,10)):
            z["small"]+=1
            A=a*a+d
            if direct(n,d,a):
                assert prime(n) and compact(n,*project(n,d,a))
                z["direct"]+=1
            if compact(n,d,a,a+1):assert prime(n)
    assert general(911,5,[(3,2),(3,2)],[(65,1,2,8,0,0)])
    assert not general(911,5,[(3,2),(3,2)],[(65,2,2,8,0,0)])
    assert not general(911,5,[(3,2),(3,2)],[(65,1,3,8,0,0)])
    assert jac(5,33)==-1 and jac(5,3)==-1 and jac(5,11)==1
    assert pow(4,3,9)==1 and 4%3==1
    assert pow(4,2,15)==1 and pow(11,2,15)==1 and (4-1)*(11-1)%15==0
    assert mul((1,1),(1,-1),4,5)==(0,0)
    # 检查分裂、零因子、素数幂和降阶的支撑。
    for n in range(3,120,2):
        N=n*n-1;F=N&-N
        ps=[i for i in range(3,n+1,2) if n%i==0 and prime(i)]
        for d in range(1,min(9,n)):
            if gcd(d,n)!=1:continue
            for a,c in product(range(min(n,12)),repeat=2):
                A=(a*a+d*c*c)%n
                if gcd(A,n)>1:z["nonunit"]+=1;continue
                z["half"]+=1
                u,w=power((a,c),(n+1)//2,d,n)
                if u or (d*w*w+A)%n:continue
                assert power((a,c),n,d,n)==(a,-c%n)
                assert power((a,c),N//2,d,n)==(n-1,0)
                for r in ps:
                    rr=r-1 if jac(-d,r)==1 else n-r
                    z["split" if jac(-d,r)==1 else "inert"]+=1
                    assert rr%F==0
                if general(n,d,[(a,c)]*2,[]):assert prime(n)
    for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47]:
        for d in range(1,p):
            if jac(-d,p)!=-1:continue
            for D in range(3,p+2,2):
                if (p+1)%(2*D):continue
                good=0
                for a in range(p):
                    c,w=power((a,1),(p+1)//(2*D),d,p)
                    good+=jac(a*a+d,p)==-1 and c!=0
                assert good==(p+1)//2*(D-1)//D
                z["mass"]+=1
    print(z)

if __name__=="__main__":test()
