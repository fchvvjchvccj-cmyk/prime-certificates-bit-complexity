"""独立逐项求和、缩小交格及双分支范数回代。只在云端运行。"""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json
from joint_probe import ctx, x, y, read, fmpz_mat
from orbit_cases import pull

def statistics(d, h, a, b, cut):
    support = [(i,j) for j in range(h+1) for i in range(d+1) if i-j<=d-cut]
    dim = len(support)
    sx, sy = map(sum, zip(*support))
    sn = sum(max(0,a-min(i,j)) for i,j in support)
    sc = sum(max(0,b-i) for i,j in support)
    if not cut:
        assert 6*sn == a*(a+1)*(3*d+3*h+5-2*a)
    assert 2*sc == (h+1)*b*(b+1)
    def margin(u,v):
        return dim*(a*(2+u+v)+b*(1+u))-7*sn-6*sc-sx*u-sy*v
    m = min(margin(0,0),margin(F(3,2),0),margin(0,F(3,2)))
    print("交格", dim,sx,sy,sn,sc,m)
    return m

def constants():
    for h in range(8,177,8):
        assert statistics(2*h,h,3*h//8,h//2,0)==F(h*(11*h*h-1788*h-1344),512)
    assert statistics(64,26,11,13,24)==4
    T,J=F(3,8),F(1,2)
    def phi(u,v):
        return T*(2+u+v)+J*(1+u)-(2*u+v)/2-7*(3*T*T/2-T**3/3)/2-6*J*J/4
    assert phi(F(2,5),F(3,5))==F(75,1024)
    assert phi(0,F(3,2))==phi(F(3,2),0)==F(11,1024)
    cap=F(42139,6392)
    for a, ends in enumerate(([25,24,24,24,23],[24,24,24,24,23])):
        shape=[(i,j) for j,d in enumerate(ends) for i in range(d+1)]
        sc=sum(max(0,8-i-min(i,j)) for i,j in shape)
        assert sc==130
        for u in ((F(3,10),F(8,17)) if not a else (F(8,17),F(11,20))):
            w=cap-F(11,2)-2*u
            gap=sum(8*(1+u)-i*u-j*w for i,j in shape)-sc*(cap-1)
            assert gap>=0 and (gap==0)==(u==F(8,17))
            print("翼",len(shape),u,w,sc,gap)

def test(n,k,r):
    P,C,_=read(n)
    E=1+P*x
    L=1+P*E*y
    e=1+P*k
    f=1+P*e*r
    assert n%f==C%e==0 and gcd(n,C)==1
    d,h,a,b,cut=5,3,2,2,2
    shape=[(i,j)for j in range(h+1)for i in range(d+1)if i-j<=d-cut]
    rows=[]
    det=1
    for i,j in shape:
        t=min(i,j)
        det*=n**max(a-t,0)*C**max(b-i,0)
        for g in (C**b*n**max(a-t,0)*E**(i-t)*y**(j-t)*L**t,
                  n**a*C**max(b-i,0)*E**i*y**j,
                  C**b*n**a*x**i*y**j):
            assert set(g.to_dict())<=set(shape)
            rows.append([int(g[u,v])for u,v in shape])
    M=fmpz_mat(fmpz_mat(rows).hnf().tolist()[:len(shape)])
    assert abs(M.det())==det
    for row in M.tolist():
        assert sum(int(v)*k**i*r**j for v,(i,j) in zip(row,shape))%(e**b*f**a)==0
    print("截角真实交格",n,len(shape),det.bit_length())

def inverse():
    for n,data in json.loads(Path("checkpoints/cases.json").read_text()):
        P,C,t=read(n)
        E=1+P*x
        L=1+P*E*y
        Q=ctx.from_dict({tuple(i):z for i,z in data})
        A,_=pull(Q,P,t)
        for U,_ in A.factor()[1]:
            m,q=map(int,U.degrees())
            W0=sum(int(z)*x**int(i)*(C-E*y)**int(j)*(E*L)**(q-int(j))
                   for (i,j),z in U.to_dict().items())
            W=next(g for g,_ in W0.factor()[1] if g.degrees()[1])
            assert U*W in (A,-A)
            d=0
            while not W0%E:
                W0=W0//E
                d+=1
            delta=q-d
            assert -q<=delta<=q
            lim=(m+q+delta-int(W.degrees()[0])+1)//2
            assert all(i<=m-max(0,lim-j) for i,j in U.to_dict())
            print("换根",m,q,delta,lim)

if __name__=="__main__":
    constants()
    test(3**5*7,1,1)
    inverse()
