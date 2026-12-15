"""双移位与旧坐标的独立交叉检查，保留原始超次数行。"""
from fractions import Fraction as F
from math import gcd, ceil, isqrt
from flint import fmpq_poly as Q
import ray_grid as rg
from mid_grid import Z, chart, clear, report, kernel, vol, shorten


def shift(A,a,T,alpha,bound):
    z=Q([0,1])
    D=z*z+1
    R=ceil(T-bound)
    def pair(x=0,y=0):
        return Q(x),Q(y)
    def add(u,v):
        return u[0]+v[0],u[1]+v[1]
    def mul(u,v):
        return u[0]*v[0]+A*u[1]*v[1],u[0]*v[1]+u[1]*v[0]
    def scale(u,c):
        return u[0]*c,u[1]*c
    def total(seq):
        w=pair()
        for u in seq:
            w=add(w,u)
        return w
    L=rg.parts(A,Q([0,1]))[2]
    p=[pair()]
    for i in range(1,R):
        a1=lambda j:pair(1-z*z,z*([0,12,8*A-4][j])/A)
        b=add(scale(a1(i),z) if i<=2 else pair(),
              pair(-z*L[4-i]/A if i<=4 else 0,(1-z*z)/A if i==4 else 0))
        lin=total(scale(mul(a1(j),p[i-j]),D**(2*j-1)) for j in range(1,min(3,i)))
        quad=total(scale(mul(p[j],p[i-j]),z) for j in range(1,i))
        p.append(scale(add(scale(b,D**(2*i-2)),add(lin,quad)),-1))
    psi=[pair(z)]+[scale(q,D) for q in p[1:]]
    # 在不同实代数表示中，直接验证未展开的二次关系。
    def prod(u,v):
        return [total(mul(u[j],v[i-j]) for j in range(i+1)) for i in range(R)]
    sq=prod(psi,psi)
    for i in range(R):
        v=add(scale(sq[i],z),scale(psi[i],1-z*z))
        for j in range(1,min(3,i+1)):
            v=add(v,scale(mul(a1(j),psi[i-j]),D**(2*j)))
        if i<=4:
            v=add(v,scale(pair(-z*L[4-i]/A,(1-z*z)/A if i==4 else 0),D**(2*i)))
        assert v==pair()
    powers=[[pair(1)]+[pair()]*(R-1),psi]
    for j in range(2,(T-4*a)//2+1):
        powers.append(prod(powers[-1],psi))
    def B(n):
        return z**(a+n+1)-(-1 if n%2 else 1)*z**(a+1-n)
    def templates():
        for e in range(T-4*a+1):
            if e<2:
                for i in range(a+1):
                    yield e,0,i+1,(a+i)%2
            else:
                for n in range(-a,a+2):
                    yield e,1,n,(a+n)%2
                for j in range(1,e//2):
                    yield e,j+1,a+1,(2*a+1+j)%2
    specs=list(templates())
    rows={(r,i):[F(0)]*len(specs) for r in range(R)
          for i in range(ceil((T-bound-r)/alpha))}
    for col,(e,j,n,odd) in enumerate(specs):
        start=T-4*a-e
        for l in range((R-start) if j else min(1,R-start)):
            u=scale(powers[j][l],B(n))
            if j:
                u=add(u,scale(powers[j-1][l],B(n-1)))
            u=scale(u,D**(2*(R-l)))
            if odd:
                u=u[1]*A,u[0]
            for parity,poly in enumerate(u):
                for i,x in enumerate(poly):
                    if x:
                        assert i%2==parity
                        if (start+l,i) in rows:
                            rows[start+l,i][col]=F(int(x.numerator),int(x.denominator))
    return rows


def size(rows):
    print('分子/分母',rg.bits(x.numerator for v in rows for x in v),
          rg.bits(x.denominator for v in rows for x in v))


def dependent(V):
    # 选首组独立行。四维核基的整幺模变换只为统计互补子式。
    B,piv,free=kernel(V)
    ind=kernel(V.transpose())[1]
    assert len(ind)==len(piv)
    fac=abs(int(Z([[V[i,j] for j in piv] for i in ind]).det()))
    g,e=divmod(fac,abs(int(Z([B.tolist()[i] for i in free]).det())))
    assert not e
    C,U=B.transpose().lll(transform=True)
    assert abs(U.det())==1 and C==U*B.transpose()
    rows=sorted(C.transpose().tolist(),key=lambda v:-sum(x*x for x in v))
    norm=[int(sum(x*x for x in v)) for v in rows]
    peak=0
    def visit(first,block,area):
        nonlocal peak
        for i in range(first,len(rows)):
            if area*norm[i]**(4-len(block))<=peak**2:
                break
            b=block+[rows[i]]
            X=Z(b)
            if len(b)==4:
                peak=max(peak,abs(int(X.det())))
            else:
                visit(i+1,b,int((X*X.transpose()).det()))
    visit(0,[],1)
    print('独立行/子式/公因子/体积',len(ind),(peak*g).bit_length(),g.bit_length(),isqrt(vol(B)).bit_length())
    return B,piv,free


def run(A,d,a,alpha):
    bound=a*(4-alpha)-1
    T=int(bound+alpha*d)
    print('窗口',A,d,a,alpha,T)
    cols=list(rg.normalized(A,a,T))
    data={}
    for j,(p,t,top) in enumerate(cols):
        for (l,i),x in p.to_dict().items():
            l,i=int(l),int(i)
            data.setdefault((l,i),[F(0)]*len(cols))[j]=F(int(x))*F(A)**(i//2-t)
    bad,good=[],[]
    for v in range(T,-1,-1):
        for i in range(v//2+1):
            (bad if v-alpha*i>bound or i>d else good).append((v-2*i,i))
    raw=[data.get(v,[F(0)]*len(cols)) for v in bad]
    new=shift(A,a,T,alpha,bound)
    rows=[new[T-l-2*i,i] if i<=d else raw[j] for j,(l,i) in enumerate(bad)]
    # 按原坏行取单位三角子系统，另验剩余负幂位置和全部高次行。
    size(raw)
    size(rows)
    M=Z([clear(v) for v in raw])
    import mid_grid
    temp=[]
    def inspect(v):
        temp.append(v)
        return clear(v)
    mid_grid.clear=inspect
    N=chart(A,a,T,bad,raw)
    mid_grid.clear=clear
    size(temp)
    S=Z([clear(v) for v in rows])
    for name,V in zip(['旧','平方','移位'],[M,N,S]):
        print('非零',sum(bool(x) for x in V.entries()))
        if (d,a)==(31,13):
            B,piv,free=dependent(V)
            print(name,V.nrows(),len(piv),len(free),rg.bits(V.entries()),vol(B).bit_length())
        else:
            B,piv,free=report(name,V)
        if V is M:
            ref=B
        assert (V*ref).is_zero() and (M*B).is_zero() and vol(B)==vol(ref)
    assert (Z([clear(v) for v in new.values()])*B).is_zero()
    print('全过滤/高次',len(new),sum(i>d for l,i in bad))
    sub=piv+free[:2]
    w,stat=shorten(kernel(Z([[v[j] for j in sub] for v in S.tolist()]))[0])
    vec=[0]*len(cols)
    for j,x in zip(sub,w.entries()):
        vec[j]=int(x)
    vals=clear([sum(x*y for x,y in zip(data.get((l,i),[]),vec))/F(A**(i//2)) for l,i in good])
    content=gcd(*vals)
    vals=[x//content for x in vals]
    print('短解/本原/调用',rg.bits(vec),rg.bits(vals),stat)
    old,_=rg.old(A,a,d,good)
    W=[vals]
    for v in kernel(old)[0].transpose().tolist():
        if Z(W+[v]).rank()>len(W):
            W.append(v)
    rg.verify(A,a,d,good,old,Z(W).transpose())


if __name__=='__main__':
    for args in [(6,17,6,F(1)),(20,17,6,F(1)),(6,30,12,F(7,8)),
                 (6,31,13,F(9,10)),(6,35,14,F(4,5)),(6,39,16,F(3,4))]:
        run(*args)
