"""人为构造高次互补分支和退化情形，检查投影输入不变量。"""
from joint_probe import ctx,x,y,read,roots
from math import gcd
from pathlib import Path
import json

def val(f,p):
    a=0
    g=gcd(*(int(z) for z in f.to_dict().values()))
    assert g
    while g%p==0:
        a+=1
        g//=p
    return a

def pull(Q,P,t):
    E=1+P*x
    D=E*(1+P*E*y)
    N=t-x-E**2*y*(1-y)
    q=int(Q.degrees()[1])
    R=sum(int(a)*x**int(i)*N**int(h)*D**(q-int(h)) for (i,h),a in Q.to_dict().items())
    tau=0
    while not R%E:
        tau+=1
        R=R//E
    assert tuple(R.degrees())==(int(Q.degrees()[0])+2*q-tau,2*q)
    return R,tau

def sample():
    P,k,l,r=4,1,1,1
    s=1+P*l-r
    e=1+P*k
    f,g=1+P*e*r,1+P*e*s
    n=f*g
    _,C,t=read(n)
    assert C%25==0 and n==3**5*7
    E=1+P*x
    S=2+P*E*(1+P*y)
    V=[2,S]
    for j in range(3):
        V.append(S*V[-1]-n*V[-2])
    data=[]
    for q in (2,3,4):
        h=n*(3 if q>2 else 2)
        a=3*(x-k)-f**(q-1)-h//f
        Q=(n**q+a*n*V[q-1]+h*V[q]+n*a*a+h*a*S+h*h)//n
        assert not Q(k,l)
        factors=[(b,m) for b,m in Q.factor()[1] if b.degrees()[1]]
        assert len(factors)==1 and factors[0][1]==1
        Q=factors[0][0]
        R,tau=pull(Q,P,t)
        assert not R(k,r) and not R(k,s)
        uv=R.factor()[1]
        assert len(uv)==2
        scores=[]
        for U,m in uv:
            assert m==1 and U.degrees()[1]==q
            H=sum(int(b)*x**int(i)*(P*E)**(q-int(j))*(n*y-1)**int(j)
                  for (i,j),b in U.to_dict().items())
            scores.append((val(H,3),val(H,7)))
        assert all(a>0 and b>0 for a,b in scores)
        assert tuple(map(sum,zip(*scores)))==(5*q,q)
        if q>2:
            assert any(a!=5*b for a,b in scores)
        Z=(E*y-(t-x))**q-E**(2*q)*(x-k+(-r*s)**q)
        assert not Z(k,l) and len(Z.factor()[1])==1
        assert pull(Z,P,t)[1]==2*q
        assert not (Q*(x+1)).resultant(Q*(y+2),'y')
        # 换根后逐素数清内容，保留非均匀参数。
        L=1+P*E*y
        for i,(U,_) in enumerate(uv):
            W=sum(int(b)*x**int(j)*(C-E*y)**int(z)*(E*L)**(q-int(z))
                  for (j,z),b in U.to_dict().items())
            c3,c7=scores[i]
            divisor=3**c3*7**c7
            assert not W%divisor
            W=W//divisor
            d=q
            while not W%E:
                W=W//E
                d-=1
            other=uv[1-i][0]
            assert W==other or W==-other
            assert abs(d)<=q and abs(other.degrees()[0]-U.degrees()[0]-d)<=q
            def local(A,p):
                h=A.compose(C*x,y)
                return val(h,p)
            for p in (5,17):
                assert local(other,p)-local(U,p)==d*(2 if p==5 else 1)
        print('互补',q,'两处分配',scores,'最大损失',2*q)
        data.append([n,[[list(map(int,k)),int(a)] for k,a in Q.to_dict().items()]])
    for n in (104329,226981):
        P,C,t=read(n)
        pairs=[(i,j) for i in range(1,10) for j in range(1,50)
            if n%(1+P*(1+P*i)*j)==0 and (1+P*(1+P*i)*j)**2<=n and
            (n//(1+P*(1+P*i)*j)-1)%(P*(1+P*i))==0]
        assert pairs
        print('重复',n,pairs[:1])
    assert roots((x-1)**2)==[1]
    Z=(2+P*E*(1+P*y))**2-4*f*g
    T,_=pull(Z,P,(f*g-1-P)//(P*P))
    assert all(m==2 for _,m in T.factor()[1])
    Path('checkpoints/cases.json').write_text(json.dumps(data))

if __name__=='__main__':
    sample()
