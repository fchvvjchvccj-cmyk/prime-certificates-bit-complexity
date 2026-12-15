"""同输入对照。旧法只额外检查公开的一个块，不读取 n 六次方减一的分解。"""
from math import gcd
from race_clasp import verify
from race_thirteen import params, maincheck, project, I
from race_hex_shared import shared
from race_hex import Algebra,Lattice,direction,X,sub,con,phi
from fractions import Fraction
from decimal import Decimal as D, getcontext

def bill(e):
    return e.bit_length()+e.bit_count()-2

def compare(n,a):
    P,C,H=params(n)
    c=(n-1)//(3*P)
    d=C[0]
    z,ok=project(c,2*P,a)
    w,ok2=project(d,P//2,13)
    assert ok and ok2 and verify(n,z,w)
    g=bill((c-1)//(2*P))+bill((d-1)//(P//2))
    test=bill(P)+bill(P//4)+bill(3*P)+3*bill((n-1)//2)
    print("new",n.bit_length(),g,test,g+2*test,"payload",c.bit_length()+d.bit_length())
    tries=[13,5,3,2,7,11,17,19,23,29,31,37,41,43,47]
    failures=tries[:tries.index(a)]
    assert all(not project(c,2*P,v)[1] for v in failures)
    print("inc failures",len(failures),g+2*test+len(failures)*(bill((c-1)//(2*P))+bill(P)))
    # 对照端免费给出一个已核验的素数块，旧法不计取得费用。
    assert I(c).is_prime() and c*c>n and n%c==1
    parts=(c,1,1,1)
    L=Lattice(n,parts)
    B=Lattice(n,tuple(v//a for v,a in zip(phi(n),parts)))
    for t in range(1000):
        j=direction(n,t)
        if j not in (1,5):continue
        A=Algebra(n,t)
        A.steps.clear()
        Y=[]
        for base in (3,4):
            (u,v),=shared(A,j,A.red(sub(X,con(base))),B.projection(),4)
            Y.append(A.mul(u,A.inverse(v)))
        gen=A.steps.copy()
        costs=[]
        for _ in range(2):
            A.steps.clear()
            f=n
            for y in Y:
                check=shared(A,j,y,L.tests+(L.short(1),),1)
                assert all(u==v for u,v in check[:3])
                f=gcd(f,*sub(*check[3]))
            costs.append(A.steps.copy())
        if f==1:
            print("old",t,dict(gen),dict(costs[0]),gen["mul"]+sum(r["mul"] for r in costs),"payload",13*n.bit_length())
            return
    raise AssertionError

def bounds():
    getcontext().prec=35
    for i in (0,1,2):
        l,r=D(0),D(1)/4
        for _ in range(96):
            m=(l+r)/2
            a=(1-(1-4*m).sqrt())/2
            b=(1-(1-2*m).sqrt())/2
            if m+a*a+2*i*b*b>D(1)/4:r=m
            else:l=m
        print("threshold",1+i,r)
    print("reduced",(D(13).sqrt()-3)/4)
    for m in [Fraction(169,1000),Fraction(11,64)]:
        a,b=(Fraction(2153,10000),Fraction(9315,100000)) if m==Fraction(169,1000) else (Fraction(7,32),Fraction(3,32))
        print(m,"margins",*[float(z) for z in [m-a*(1-a),m-2*b*(1-b),m+a*a+4*b*b-Fraction(1,4)]])
    for b in (65536,2097152):
        N=(b+16385)//16384
        W=147459*N+1
        print("clock",b,N,W,288*N,3*b+W+25+4*W*(b-2),2*b+W+14+(4*W-1)*(b-2))
    n=1452193
    P,C,H=params(n)
    print("tri cost",bill((n-1)//2),[bill((c-1)//h) for c,h in zip(C,H)],[bill(h//2) for h in H])

if __name__=="__main__":
    bounds()
    for n,a in [(34503229633,7),(576460828390198273,3),(39614081257159073442576924673,7),(11150372599265311570768953794197458404769793,3)]:
        compare(n,a)
