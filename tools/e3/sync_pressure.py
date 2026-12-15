"""按有理分段二次函数精确决定所有矩形反设。"""
from joint_rows import sc,F
from joint_verify import values
from sys import argv
def peak(p,x,side):
    u,v,t=p
    B=7-t
    A,c=1+u,B-1
    _,sides=values(p,True,x)
    m,b,k,H,V,_,_=sides[side]
    q,L=x[0],x[8]
    # 每个分段，z 上的目标均是二次。T 和 R 的上下界为仿射函数。
    den=B*(m+q-2*k)
    ts=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
    if den>0:ts.append(((m*(1+A+V)-k*B)/den,(q*(1+A+V)-k*B)/den))
    rs=[(F(0),F(0)),(F(0),F(1)),((m*A-L/2+c*b)/(c*q),A/c)]
    best=None
    for a,d in ts:
        for e,f in rs:
            low=F(0)
            high=None
            for i,j in [(a,d),(1-a,-d),(-a,1-d),(e,f),(-e,1-f)]:
                if j>0:low=max(low,-i/j)
                if j<0:high=min(high,-i/j) if high is not None else -i/j
                if not j and i<0:high=-1
            if high is not None and high<low:continue
            def gain(z):
                T=a+d*z
                R=e+f*z
                return z*(H-b*A-m*u-q*V)-(q*u*z*z+m*V)/2+T*((1+A+V)*(m+q*z)-k*B*(1+z))-den*T*T/2+R*(A*(m+q*z)-L/2+b*c)-c*q*R*R/2
            l=(gain(F(1))-gain(F(-1)))/2
            h=gain(F(1))-l-gain(F(0))
            zs=[low]
            if high is not None:zs.append(high)
            else:assert h<0 or (not h and l<=0)
            if h<0 and -l/(2*h)>=low and (high is None or -l/(2*h)<=high):zs.append(-l/(2*h))
            for z in zs:
                item=(gain(z),side,z,a+d*z,e+f*z)
                if best is None or item>best:best=item
    return best
def pressure(u,v,d):
    p=F(u,100),F(v,100),-F(d,100)
    sl=3*u+v>=100+d
    trial=[]
    for step in range(35):
        rows=sc.forms(p,sl,trial)
        y,x,a=sc.solve([w if i<79 else w-F(1,10**5) for i,w in enumerate(rows)])
        if a>0:return
        cand=[peak(p,x,i) for i in range(2)]
        if max(cand)[0]<=0 and min(values(p,sl,x)[0])>=0 and min(x)>=0:
            print('严格可行',p,list(map(str,x)),[str(c[0]) for c in cand],flush=True)
            return
        for gain,i,z,T,R in cand:
            if gain>0 and z>0:
                def grid(r):return F((10**6*r).floor(),10**6)
                z,T,R=map(grid,(z,T,R))
                if z==0:continue
                h=min(z,F(1))/10**8
                trial.append((i,z,max(h,min(1-h,z-h,T)),min(z-h,R)))
if __name__=='__main__':
    for d in map(int,argv[1:]):
        for u,v in [(40,35),(41,50),(45,50)]:
            if v>=50 or 2*u+v<=100+d:pressure(u,v,d)
