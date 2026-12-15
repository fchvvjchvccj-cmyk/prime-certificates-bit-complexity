"""不导入搜索器。以齐次坐标直接构造各行，检查二分树与三次型。"""
import json
import sys
from pathlib import Path
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from flint import fmpq as Q, fmpq_mat as Matrix

def values(point, slant, x):
    u,v,t = point
    B=7-t
    c=B-1
    W=B-4-2*u-v
    A=1+u
    D=W+u
    d=2+u+v
    f=A+v+1
    G=B-f
    q,m,n,b,g,k,H,K,L,h,J,e,M,r,a=x
    p=m+n-q+b+g-e
    Z=H+G*q-B*k
    R=K-A*e
    delta=b-g
    s=[q,H-f*k-u*M,M+q-b-m,M+q-g-n,K-2*M*u,
       D*(K+d*(J-h)+c*h-L+2*M)+K-2*M*u,
       K-u*p-u*e-b-g,q-k,q-b,q-g,q-e,q-J,J-h-e,h-b-g,K-D*q,R-p*u,
       H+Z-(K+f*q),K+G*q-H-Z,L/2-c*b,L/2-c*g,H-(f-1)*q,Z-(G-1)*q,
       q+m-n+delta,q+n-m-delta,
       A*K+u*(d*(J-h)+c*h-L)-W*(e+h),K+d*(J-h)+c*h+p+e-L,
       u*L-(2*A-D/2)*K-((2*A-D)**2*q/2 if slant else 0),
       A*(K-D*J)-u*d*h,2*(p+R)+c*e-L]
    sides=[(m,b,k,H,v,r,a),(n,g,q-k,Z,W,h-r,q-J-a)]
    for i,(m0,be,k0,H0,V,j,z) in enumerate(sides):
        H1=H0-A*be
        diff=m-n+delta
        s.extend([m0+H1-(q+(-1)**i*diff)*min(V,1)/2-L/2+c*be,
                  H0+q-B*k0,H1-m0*u])
    s.extend([r-b,h-r-g,q-a-J])
    for m0,be,k0,H0,V,j,z in sides:
        l=m0+be-M
        F=A+V
        height=H0-u*M
        cost=(1+F)*l+B*(k0-l)
        low=H0-F*j
        residue=low-(F+1)*z+c*j-L/2
        s.extend([l,height-cost,height-cost+l-be,height-(1+F)*k0+l-be,
                  height-cost-be,H0+M-c*(b+g-be)-F*be,
                  A*(H0-F*(J+z))-u*(c-F)*(h-j),
                  low+m0+be-j-B*(k0-z),residue+m0+be-j,residue+M,J-h])
    s.extend([H+ m-A*M-(f+1)*k,Z+n-A*M-(G+Q(1,2))*(q-k),p+e-2*M])
    return s,sides

# 选十个内插节点，保证小根指数在 1 以下、大根指数在 1 以上。
corners=[(Q(1,4),Q(0),Q(0)),(Q(1,2),Q(0),Q(0)),
         (Q(1,4),Q(1,2),Q(0)),(Q(1,4),Q(0),Q(1,2))]
pairs=list(combinations_with_replacement(range(4),2))
def mid(p,r):
    return tuple((a+b)/2 for a,b in zip(p,r))
points=[mid(corners[i],corners[j]) for i,j in pairs]
def polar(p,r):
    a=(Q(1),)+p
    b=(Q(1),)+r
    return [(a[i]*b[j]+a[j]*b[i])/2 for i,j in pairs]
inverse=Matrix([polar(p,p) for p in points]).inv()

@lru_cache(None)
def base(slant):
    return [[values(p,slant,[Q(i==j) for i in range(15)]) for j in range(15)]
            for p in points]

def read(slant,trial,y):
    assert all(a>=0 for i,a in y)
    data=[]
    for p,basis in zip(points,base(slant)):
        u,v,t=p
        B=7-t
        A=1+u
        row=[]
        for jj,(xs,sides) in enumerate(basis):
            q=Q(jj==0)
            M=Q(jj==8)
            total=Q(0)
            for i,weight in y:
                assert 0<=i<len(xs)+len(trial)
                if i<len(xs):
                    value=xs[i]
                else:
                    side,z,T,R=trial[i-len(xs)]
                    assert side in (0,1) and 0<T<1 and T<z and 0<=R<z
                    m,b,k,H,V,_,_=sides[int(side)]
                    H-=A*b
                    C=B-1
                    # 按原矩形环境格的目标、列权、两个局部指标分别记账。
                    target=(m+q*z)*(T*(1+A+V)+R*A)
                    cols=z*(m*u+q*V)+(q*u*z*z+m*V)/2
                    loc=B*((m+q)*T*T/2+k*T*(1+z-T))+C*q*R*R/2+R*(M/2-C*b)
                    value=cols+loc-target-z*H
                total+=weight*value
            row.append(total)
        data.append(row)
    return inverse*Matrix(data)

def split(S,bit):
    i,j=max(combinations(range(4),2),key=lambda ij:sum((a-b)**2 for a,b in zip(S[ij[0]],S[ij[1]])))
    R=list(S)
    R[(i,j)[int(bit)]]=mid(S[i],S[j])
    return R

def check(index):
    group=index//32
    O,X,Y,Z=corners
    a,b,c=(Q(1,3),Q(0),Q(0)),mid(O,Y),mid(O,Z)
    R=[[Y,(Q(25,48),Q(1,2),Q(0)),(Q(1,4),Q(29,32),Q(0)),(Q(1,4),Q(1,2),Q(13,32))],
       [O,a,b,c],[a,b,c,Z],[a,b,Y,Z],[a,X,Y,Z]][group]
    for bit in f'{index%32:05b}':
        R=split(R,bit)
    leaves,expected,cert=json.loads(Path(f'checkpoints/extra-{index}.json').read_text())
    data={}
    used=set()
    for p,trials,y in cert:
        trials=[tuple(map(Q,t)) for t in trials]
        ys=[(i,Q(w)) for i,w in y]
        assert sum(a for _,a in ys)<=1
        a=read(group!=1,trials,ys)
        assert max(map(abs,a.entries()))<=100
        data[tuple(map(Q,p))]=a
        used.update(trials[i-63] for i,w in ys if i>=63)
    paths=sorted(leaves)
    assert all(not j.startswith(i) for i,j in zip(paths,paths[1:]))
    assert sum(Q(1,2**len(p)) for p in paths)==1
    best=Q(1)
    for path in paths:
        S=R
        for bit in path:
            assert bit in '01'
            S=split(S,bit)
        mat=Matrix([polar(S[i],S[j]) for i,j in pairs])
        table={}
        for i,P in enumerate(S):
            for (j,k),row in zip(pairs,(mat*data[P]).tolist()):
                table[i,j,k]=table[i,k,j]=row
        for i,j,k in combinations_with_replacement(range(4),3):
            best=min(best,-max(a+b+c for a,b,c in zip(table[i,j,k],table[j,i,k],table[k,i,j]))/3)
    assert best==Q(expected) and best>Q(1,4000000)
    print(index,len(leaves),len(cert),max(map(len,paths)),best,len(used),flush=True)

if __name__=='__main__':
    if sys.argv[1]=='sum':
        rows=[s.split() for s in Path(sys.argv[2]).read_text().splitlines()]
        assert sorted(int(s[0]) for s in rows)==list(range(160))
        for g in range(5):
            part=[s for s in rows if int(s[0])//32==g]
            print(g,sum(int(s[1]) for s in part),sum(int(s[2]) for s in part),
                  max(int(s[3]) for s in part),min(Q(s[4]) for s in part))
        print('总叶数',sum(int(s[1]) for s in rows))
    else:
        check(int(sys.argv[1]))
