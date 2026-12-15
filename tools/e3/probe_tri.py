"""二次整除的斜边支撑直接作第一层，联合仿射界搜索。"""
from fractions import Fraction as F
from itertools import combinations

def row(a,b,path):
    n=sum(path)
    x=sum(t*(t-1)//2 for t in path)
    y=sum(j*t for j,t in enumerate(path))
    if b:
        s=sum(max(a-min(i,j),0) for j,t in enumerate(path) for i in range(t))
        t=sum(max(b-i,0) for t in path for i in range(t))
        return n*(2*a+b)-7*s-6*t,n*(a+b)-x,n*a-y,s+t
    t=sum(max(a-i-2*j,0) for j,t in enumerate(path) for i in range(t))
    return n*a-6*t-3*y,n*a-x+y,y,t+y

def solve(u,v,eps):
    out=[]
    for a in range(1,32):
        for b in ([0]+list(range(1,12)) if a<11 else [0]):
            # 在给定尺度，按行长取后缀最大值。
            old=[(0,0,())]*101
            for j in range(35):
                for i in range(99,-1,-1):old[i]=max(old[i],old[i+1])
                score,n,r=old[0]
                new=[(score,n,r+(0,))]
                w=0
                for i in range(100):
                    if b:
                        w+=a*(2+u+v)+b*(1+u)-i*u-j*v-(7+eps)*max(a-min(i,j),0)-(6+eps)*max(b-i,0)
                    else:
                        w+=a*(1+u)-i*u-j*(3+eps-u-v)-(6+eps)*max(a-i-2*j,0)
                    score,n,r=old[i if b else i+1]
                    item=(score+w,n-i-1,r+(i+1,))
                    new.append(item)
                    if item[0]>.05:
                        out.append((-item[1],a,b,item[2]))
                        break
                if len(new)<101:break
                old=new
    return min(out)

def cut(poly,l,e):
    A,B,C,D=l
    A-=e*D+.04
    out=[]
    for (x,y),(z,w) in zip(poly,poly[1:]+poly[:1]):
        d=A+x*B+y*C
        f=A+z*B+w*C
        if d<=0:out.append((x,y))
        if d*f<0:out.append(((z*d-x*f)/(d-f),(w*d-y*f)/(d-f)))
    return out

def search(eps):
    poly=[(.25,0),(.25,1.26),(.5,1.01),(1.01,0)]
    rows=[]
    for _ in range(30):
        if not poly:break
        u,v=[sum(p[i] for p in poly)/len(poly) for i in range(2)]
        n,a,b,path=solve(u,v,eps)
        l=row(a,b,path)
        rows.append((n,a,b,path,l))
        print(round(u,5),round(v,5),rows[-1],flush=True)
        poly=cut(poly,l,eps)
    cand=[]
    for triple in combinations(rows,3):
        l=[p[-1] for p in triple]
        w=[x[1]*y[2]-x[2]*y[1] for x,y in zip(l[1:]+l[:1],l[2:]+l[:2])]
        if min(w)*max(w)<=0:continue
        w=list(map(abs,w))
        d=sum(p[0]*h for p,h in zip(l,w))
        t=sum(p[3]*h for p,h in zip(l,w))
        if d>eps*t:cand.append((max(p[0] for p in triple),-F(d,t),w,triple))
    if cand:print("组合",min(cand),flush=True)


def verify():
    for delta,weights,shapes in [
        (F(1,30000),[34344,21888,78390],
         [(15,0,[47,43,39,34,30,26,22,18,13,9,5,1]),
          (15,0,[46,42,38,34,30,26,22,18,13,9,5,1]),
          (4,5,list(range(17,29))+[19])]),
        (F(1,100),[44564,165955,84664],
         [(15,0,[45,41,37,33,29,25,21,18,14,10,4]),
          (4,5,list(range(17,29))+[24]),
          (15,0,[47,42,38,34,30,26,22,18,14,9,3])])]:
        vectors=[]
        for a,b,path in shapes:
            assert all(x<=y+int(bool(b)) for x,y in zip(path[1:],path))
            r=row(a,b,path)
            print(delta,sum(path),r)
            vectors.append(r)
        c,u,v,d=[sum(w*x for w,x in zip(weights,items)) for items in zip(*vectors)]
        print("恒定余量",c,u,v,d,(c-d*delta)/sum(weights))
        assert u==v==0 and c>d*delta
    # 截取旧支撑的前 146 行时，直接 y 格的充分半空间。
    cells=[(i,j) for j,n in enumerate([49,48,48,1]) for i in range(n)]
    su=sum(i for i,j in cells)
    sv=sum(j for i,j in cells)
    cost=sum(max(16-i-min(i,j),0) for i,j in cells)
    print("子格",su,sv,cost)

if __name__=="__main__":
    import sys
    verify()
    if len(sys.argv)>1:search(float(sys.argv[1]))
