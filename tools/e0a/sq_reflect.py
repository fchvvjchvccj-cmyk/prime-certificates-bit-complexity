"""原高次约束另存，普通列按首一对角做有理消元。"""
from math import gcd,comb
from fractions import Fraction as F
from flint import fmpq,fmpq_mat as Q,fmpz_mat as Z
from shift_grid import shift,rg,clear

def test(A,d,a,alpha):
    bound=a*(4-alpha)-1
    T=int(bound+alpha*d)
    h=T-4*a
    lead=[None]*(2*(a+1))
    for l in range(2,h+1):
        lead.extend((h-l,i) for i in range(2*a+1+l//2))
    bad=[]
    for r in range(T+1):
        for i in range((T-r)//2+1):
            if T-r-alpha*i>bound or i>d:bad.append((r,i))
    old={(r,i):[F(0)]*len(lead) for r,i in bad}
    for j,(p,t,top) in enumerate(rg.normalized(A,a,T)):
        for (l,i),x in p.to_dict().items():
            r,i=T-int(l)-2*int(i),int(i)
            if (r,i) in old:old[r,i][j]=F(int(x))*F(A)**(i//2-t)
    new=shift(A,a,T,alpha,bound)
    piv={v:i for i,v in enumerate(lead) if v in old and v[1]<=d}
    rest=[v for v in bad if v not in piv]
    js=[piv[v] for v in bad if v in piv]
    perm=js+[i for i in range(len(lead)) if i not in js]
    raw=[(old if v[1]>d else new)[v] for v in sorted(piv)+rest]
    S=Z([clear(v) for v in raw])
    n=len(js)
    def mat(rows,cols):
        return Q([[fmpq(x.numerator,x.denominator) for x in (row[j] for j in cols)] for row in rows])
    B=mat(raw[:n],js)
    assert B.det()==1
    U=B.inv()*mat(raw[:n],perm[n:])
    R=mat(raw[n:],perm[n:])-mat(raw[n:],js)*U
    G=Z([clear([F(int(x.numerator),int(x.denominator)) for x in row]) for row in R.tolist()])
    C,r=G.nullspace()
    assert G.rank()+n==S.rank()==len(lead)-r
    M=Z([clear(v) for v in old.values()])
    assert M.rank()==S.rank()
    vals=[]
    for i in range(r):
        c=Q([[C[j,i]] for j in range(C.nrows())])
        w=clear([F(int(x.numerator),int(x.denominator)) for x in (-U*c).entries()+c.entries()])
        g=gcd(*w)
        y=Z([[w[perm.index(j)]//g] for j in range(len(lead))])
        assert (S*y).is_zero() and (M*y).is_zero()
        vals.append((rg.bits(w),g.bit_length(),rg.bits(y.entries())))
    print(A,d,n,G.nrows(),G.ncols(),G.rank(),rg.bits(G.entries()),vals)

if __name__=='__main__':
    for i in range(1,22):
        assert Z([[comb(2*(a+b+1),a+b+1)//(a+b+2) for b in range(i)] for a in range(i)]).det()==1
    for a in [(6,17,6,F(1)),(20,17,6,F(1)),(6,31,13,F(9,10))]:test(*a)
