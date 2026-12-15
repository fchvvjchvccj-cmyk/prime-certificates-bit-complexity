"""第 39 轮有限支撑、饱和子格、对偶输入和真点回归。"""
from fractions import Fraction as F
from math import comb
from joint_probe import ctx,x,y,read,fmpz_mat,roots
from orbit_cases import pull,val
from pathlib import Path
import json

def first():
    cells=[(i,j) for j in range(26) for i in range(1+min(61,40+j))]
    N=len(cells)
    X=sum(i for i,j in cells)
    Y=sum(j for i,j in cells)
    n=sum(max(0,11-min(i,j)) for i,j in cells)
    c=sum(max(0,13-i) for i,j in cells)
    assert (N,X,Y,n,c)==(1381,36615,18610,4136,2366)
    margins=[N*(11*(8+i+j)+13*(4+i))-X*i-Y*j-28*n-24*c
             for i,j in [(1,0),(1,5),(2,4),(4,0)]]
    assert min(margins)==130
    print('首层',N,margins)
    for q in range(1,28):
        for h in range(q+1):
            # 显式首非零矩，包含两端缺项与零阶。
            s=[(-1)**(h-i)*comb(h,i) for i in range(h+1)]
            I=q-h
            assert sum(a*comb(i+I,h) for i,a in enumerate(s))==1
            assert sum(a*comb(h-i,h) for i,a in enumerate(s))==(-1)**h
    assert F(49,5)-F(45,8)-6*F(5,14)==F(569,280)

def branch():
    for n,pol in json.loads(Path('checkpoints/cases.json').read_text()):
        P,C,t=read(n)
        E=1+P*x
        L=1+P*y
        Q=ctx.from_dict({tuple(k):v for k,v in pol})
        R,tau=pull(Q,P,t)
        q=int(Q.degrees()[1])
        def chart(U,sub):
            d=int(U.degrees()[1])
            A=sum(int(a)*x**int(i)*sub**int(j)*E**(d-int(j))
                  for (i,j),a in U.to_dict().items())
            while not A%E:
                A=A//E
                d-=1
            return A,d
        T,eta=chart(Q,y-x)
        (U,_),(W,_)=R.factor()[1]
        S,b=chart(U,y)
        D,g=chart(W,y)
        assert eta==q+b+g-tau and S.degrees()[0]==D.degrees()[0]
        assert not T(1,6)
        product=sum(int(a)*x**int(i)*(t+y*y-y)**int(j)*L**(q-int(j))
                    for (i,j),a in T.to_dict().items())
        assert product in (S*D,-S*D)
        for p in (5,17):
            def local(A,Y):
                m=int(A.degrees()[0])
                Z=sum(int(a)*(C*x-1)**int(i)*P**(m-int(i))*Y**int(j)
                      for (i,j),a in A.to_dict().items())
                return val(Z,p)
            assert local(T,t+C*C*y)==2*local(S,C*y)==2*local(D,C*y)
            assert local(W,y)-local(U,y)==(b-g)*(2 if p==5 else 1)
        print('坐标',q,b,g,eta,tau)

    # 偏移不为零的人工互补对，防止两支方向反号。
    P,C,t=read(1701)
    E=1+P*x
    U=y-x
    W=C-E*y-x*E*(1+P*E*y)
    Q=t-x-E*y+(x*E)**2-x*E-P*x*E*(x+E*y)
    assert not U(1,1) and not W(1,4) and not Q(1,1)
    assert chart(U,y)[1]==1 and chart(W,y)[1]==0
    assert chart(Q,y-x)[1]==0 and pull(Q,P,t)[1]==2
    for p,c in [(5,2),(17,1)]:
        assert local(W,y)-local(U,y)==c
    print('非对称偏移通过')

def lattice(h):
    P,C,t=read(1701)
    E=1+P*x
    Q=y-t+4*E**2
    assert Q(1,6)==0 and C==425
    S=[(i,j) for j in range(h+1) for i in range(4*h+1) if 2*i+5*j<=8*h]
    T=[(i,j) for i,j in S if j<h and 2*i+5*j<=8*h-5]
    def row(A):
        a=[int(A[i,j]) for i,j in S]
        assert sum(bool(v) for v in a)==len(A.to_dict())
        return a
    a=2*h
    exp=lambda i,j:max(0,a-i-2*j)
    M=fmpz_mat([row(E**i*(y-t)**j*C**exp(i,j)) for i,j in S]+
               [row(C**a*x**i*y**j) for i,j in S])
    N=len(S)
    B=fmpz_mat(M.hnf().tolist()[:N])
    assert abs(B.det())==C**sum(exp(i,j) for i,j in S)
    assert all(sum(v*6**j for v,(i,j) in zip(r,S))%5**a==0 for r in B.tolist())
    W=fmpz_mat([row(Q*x**i*y**j) for i,j in T])
    def scale(A):
        return fmpz_mat([[v*2**i*8**j for v,(i,j) in zip(r,S)] for r in A.tolist()])
    A=scale(B)
    D=scale(W)
    G=D*D.transpose()
    den=int(G.det())
    adj=fmpz_mat([[int(v*den) for v in r] for r in G.inv().tolist()])
    assert adj*G==fmpz_mat([[den*int(i==j) for j in range(len(T))] for i in range(len(T))])
    H,U=(A*den-A*D.transpose()*adj*D).hnf(transform=True)
    k=N-len(T)
    assert abs(U.det())==1 and H.rank()==k
    kernel=fmpz_mat((U*A).tolist()[k:])
    idx=C**sum(max(0,exp(i,j)-2) for i,j in T)
    assert (kernel*kernel.transpose()).det()==idx**2*G.det()
    H=fmpz_mat(H.tolist()[:k])
    red,R=H.lll(transform=True)
    assert red==R*H and red*D.transpose()==fmpz_mat(k,len(T))
    orig=R*fmpz_mat((U*B).tolist()[:k])
    good=0
    for r,o in zip(red.tolist(),orig.tolist()):
        if sum(map(abs,r))>=den*5**a:
            continue
        A0=ctx.from_dict({p:v for p,v in zip(S,o) if v})
        elim=A0.resultant(Q,'y')
        assert not A0(1,6) and elim and 1 in roots(elim)
        good+=1
    assert good>0
    print('斜边',h,N,k,good)

if __name__=='__main__':
    first()
    branch()
    for h in [2,3,4]:
        lattice(h)
