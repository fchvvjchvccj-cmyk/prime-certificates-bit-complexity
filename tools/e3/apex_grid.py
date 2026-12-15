"""互补换根的定点参数搜索。所有正余量按整数分子和六个顶点复核。"""
from collections import Counter
from pathlib import Path
from fractions import Fraction
S=96000*16
Z=100
DEN=2*S*Z**2
TRI=((3*S//10,0),(3*S//10,S//2),(11*S//20,0))
BS=(651*S//100,33*S//5)

def forms(case,pt):
    q,k,i,l,d=case
    u,w,B=pt
    a=S+u
    V=S+w
    v=B-5*S-2*u-w
    h=(i+l)*u+q*(2*S+v)
    diff=d*a+q*(2*S+u+V)-k*B
    # 高度和赋值都乘二，保留负的下界。
    H,D=h-diff,h+diff
    for side,m,r,b,g,y in [(0,i,v,k,H,2*l*S+D-2*((l+q-d-i+1)//2)*S-2*d*(B-S)),
                            (1,l,V,q-k,D,2*i*S+H-2*((i+q+d-l+1)//2)*v+2*d*(B-S))]:
        for cross,e in enumerate([2*m*S+g-2*((m+q+(d if side==0 else -d)-(l if side==0 else i)+1)//2)*(S if side else r),y]):
            yield (g-2*m*u-2*q*r,-q*u,-m*r,2*((2*S+u+r)*m-B*b),
                   2*((2*S+u+r)*q-B*b),-B*(m+q-2*b),
                   2*a*m-e,2*a*q,-(B-S)*q)

def value(t,z,T,J):
    A,B,C,D,E,F,G,H,I=t
    return z*(Z*A+z*B)+C*Z**2+T*(Z*D+z*E+T*F)+J*(Z*G+z*H+J*I)

def solve(case,points):
    best=(-10**30,)
    for idx,group in enumerate(zip(*(forms(case,pt) for pt in points))):
        A,B,C,D,E,F,G,H,I=map(sum,zip(*group))
        for z in (150,250,100,400,600,75,200,300,500,800,1200,1800,350,125,175,55):
            T=min(99,z-1,max(1,(Z*D+z*E)//max(1,-2*F)))
            J=min(z-1,max(0,(Z*G+z*H)//(-2*I)))
            score=min(value(t,z,T,J) for t in group)
            if score>DEN//500:
                return score,idx,z,T,J
            best=max(best,(score,idx,z,T,J))
    return best

def make():
    ans=[]
    bad=[]
    def go(case,tri,b,level,route):
        pts=[(u,w,B)for u,w in tri for B in b]
        row=solve(case,pts)
        if row[0]>0:
            ans.append((*case,route,*row))
            return
        if level==0:
            bad.append((row[0],case,tri,b))
            return
        if level%3==1:
            mid=sum(b)//2
            for i,seg in enumerate([(b[0],mid),(mid,b[1])]):
                go(case,tri,seg,level-1,route+str(i))
        else:
            # 最长边二分，闭三角形包含全部边界。
            A,D,C=tri
            def dist(p,q):
                return sum((x-y)**2 for x,y in zip(p,q))
            _,A,D,C=max((dist(x,y),x,y,z)for x,y,z in [(A,D,C),(D,C,A),(C,A,D)])
            mid=tuple((x+y)//2 for x,y in zip(A,D))
            assert all(2*z==x+y for x,y,z in zip(A,D,mid))
            go(case,(A,mid,C),b,level-1,route+'0')
            go(case,(mid,D,C),b,level-1,route+'1')
    count=0
    for q in range(1,5):
        for k in range(q+1):
            for i in range(1,25+2*q):
                for l in range(1,25+2*q-i+1):
                    for d in range(-q,q+1):
                        if abs(l-i-d)>q:continue
                        go((q,k,i,l,d),TRI,BS,6,'r')
                        count+=1
    for q in range(1,5):
        for i in range(1,26+2*q):
            if 2*q<=4 and 2*i<=25+4*q:
                continue
            go((2*q,q,i,i,0),TRI,BS,6,'r')
            count+=1
    print(count,len(ans),len(bad),Counter(len(r[5]) for r in ans))
    print(sorted(bad)[:3])
    print(min(ans,key=lambda r:r[6]),Fraction(min(r[6] for r in ans),DEN))
    Path('logs/apex-grid').write_text(''.join(' '.join(map(str,r))+'\n' for r in ans))
    return bad
if __name__=='__main__':
    assert not make()
