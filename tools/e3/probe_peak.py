"""精确验证已给压力向量对连续矩形投影的最大收益。"""
from slant_cover import F,forms,solve
from slant_verify import values

def peak(p,x,side):
    u,v,t=p
    B=7-t
    c=B-1
    A=1+u
    _,sides=values(p,True,x)
    m,b,k,H,V,_,_=sides[side]
    f=1+A+V
    # 先独立最大化横坐标固定时的两个一元凹二次式。
    gain=H-b*A-m*u-V
    T=(m*f-k*B,f-k*B,B*(m+1-2*k))
    R=(m*A-x[8]/2+b*c,A,c)
    assert T[2]>0 and u>A*A/c
    def best(triple,z,cap):
        a,d,e=triple
        return max(F(0),min((a+d*z)/e,cap))
    def formula(z):
        h=best(T,z,min(z,F(1)))
        r=best(R,z,z)
        return (z*gain-(u*z*z+m*V)/2+
             sum((a+d*z)*w-e*w*w/2 for w,(a,d,e) in [(h,T),(r,R)]),z,h,r)
    knots={F(0),F(1)}
    for a,d,e in [T,R]:
        for h,w in [(0,0),(0,1),(1,0)]:
            if d!=e*w:
                z=(e*h-a)/(d-e*w)
                if z>0:knots.add(z)
    cand=[formula(z) for z in knots]
    ks=sorted(knots)
    for l,h in zip(ks,ks[1:]+[ks[-1]+2]):
        w=(h-l)/2
        a,b,c0=[formula(l+j*w)[0] for j in range(3)]
        if a+c0-2*b<0:
            z=l+w*((a-b)/(a+c0-2*b)+F(1,2))
            if l<z and (z<h or l==ks[-1]):cand.append(formula(z))
    return max(cand)

def test(p):
    trial=[]
    for i in range(60):
        rows=forms(p,True,trial)
        _,x,a=solve(rows)
        if a>0 or x[0]<=0:return
        x=[y/x[0] for y in x]
        if min(values(p,True,x)[0])<0:return
        pairs=[peak(p,x,k) for k in [0,1]]
        if max(t[0] for t in pairs)<=0:
            assert min(x)>=0
            print("压力",*p,"向量",*[str(t) for t in x],"峰值",*[str(y[0]) for y in pairs],flush=True)
            return True
        for k,(g,z,h,r) in enumerate(pairs):
            if g<=0:continue
            e=F(1,1000000)
            def near(y):return F((y*1000000).floor(),1000000)
            z=max(2*e,near(z))
            trial.append((k,z,min(z-e,1-e,max(e,near(h))),min(z-e,near(r))))

if __name__=="__main__":
    for d in [F(1,10),F(1,20)]:
        for u,v in [(35,35),(35,51),(37,51),(39,51),(41,51),(45,51),(43,51),(33,35),(37,30),(39,30)]:
            if v<50 and 2*u+v>=100+100*d:continue
            try:
                if test((F(u,100),F(v,100),-d)):break
            except (AssertionError,ZeroDivisionError):continue
