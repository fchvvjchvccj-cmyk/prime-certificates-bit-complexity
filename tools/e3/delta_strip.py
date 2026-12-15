"""折线支撑的精确驻点与第一层整数审计。"""
from joint_rows import sc,extra,b,g
from flint import fmpq as F,fmpq_mat as Mat
from itertools import combinations
from probe_tri import row

def first():
    for d,weights,shapes in [
     (25,[50246,3663653,1868924],[(34,0,[103,99,95,91,86,82,78,74,70,66,62,58,54,49,45,41,37,33,29,25,21,17,12,5]),
      (10,11,[*range(37,63),56]),(34,0,[103,98,94,90,86,82,78,74,70,66,62,58,53,49,45,41,37,33,29,25,21,17,13,8,1])]),
     (30,[7575466,615882,3426556],[(13,14,[*range(47,80),78,68]),
      (44,0,[134,130,126,122,118,113,109,105,101,97,92,88,84,80,76,71,67,63,59,55,50,46,42,38,34,29,25,21,17,13,8,2]),
      (44,0,[134,130,126,121,117,113,109,105,101,96,92,88,84,80,75,71,67,63,59,55,50,46,42,38,34,30,25,21,17,13,9,3])])]:
        vectors=[]
        for a,c,path in shapes:
            assert all(0<r<=l+bool(c) for l,r in zip(path,path[1:]))
            terms=[]
            for j,t in enumerate(path):
                for i in range(t):
                    e=max(0,a-min(i,j)) if c else 0
                    f=max(0,c-i if c else a-i-2*j)
                    terms.append((2*a+c-7*e-6*f,a+c-i,a-j,e+f) if c else
                                 (a-3*j-6*f,a-i+j,j,j+f))
            v=tuple(map(sum,zip(*terms)))
            assert v==row(a,c,path)
            vectors.append(v)
            print(d,len(terms),v)
        A,u,v,w=[sum(x*y for x,y in zip(weights,r)) for r in zip(*vectors)]
        assert u==v==0 and 100*A>d*w
        print(d,'严格',F(100*A-d*w,100*sum(weights)))

def gamma(p,x,side,a,cut):
    u,v,t=p
    B=7-t
    q,m,n,b1,b2,k,H,K,L,h,J,e,M,r,o=x
    if side:m,b1,k,H,v=n,b2,q-k,H+(B-2-u-v)*q-k*B,B-3-2*u-v
    A=1+u
    z,T,R,tau=a
    right=M-b1
    top=z+tau
    area=top-tau*tau/2
    drop=(T-tau)**2 if cut else F(0)
    rank=q*top+tau*right+(1-tau)*m
    col=q*(u*top**2/2+v*top)+m*(u*area+v/2)+(right-m)*(u*z*tau+(u+v)*tau**2/2)
    cost=((q+right)*T*T+(m-right)*drop)/2+k*((1+z)*T-T*T/2-drop/2)
    return area*(H-A*b1)+rank*((2+u+v)*T+A*R)-col-B*cost-(B-1)*q*R*R/2-(L/2-(B-1)*b1)*R

def peak(p,x,side,end=None):
    # 仅 z 和 J 无上界，配方后二次首项为负。驻点退化时沿平坦方向移到低维面。
    u,v,t=p
    assert u*(6-t)>(1+u)**2 and x[0]>0
    best=None
    for cut in (0,1):
        f=lambda w:gamma(p,x,side,w,cut)
        O=[F(0)]*4
        E=[[F(i==j) for i in range(4)] for j in range(4)]
        l=[(f(e)-f([-a for a in e]))/2 for e in E]
        H=[[f([a+b for a,b in zip(e,h)])-f(e)-f(h)+f(O) for h in E] for e in E]
        constraints=[(0,1,0,0,0),(0,-1,0,0,1),(1,-1,0,0,0),(0,0,1,0,0),(1,0,-1,0,0),
                     (0,0,0,1,0),(0,0,0,-1,1),(0,1,0,-1,0) if cut else (0,-1,0,1,0)]
        for k in range(5):
            for subset in combinations(constraints,k):
                if end!=None and constraints[5+end] not in subset:continue
                mat=Mat([r+[s[i] for s in subset] for i,r in enumerate(H)]+[list(s[:4])+[0]*k for s in subset])
                if not mat.det():continue
                y=mat.solve(Mat([[-a] for a in l]+[[-s[-1]] for s in subset]))
                w=tuple(y[i,0] for i in range(4))
                if any(sum(a*b for a,b in zip(s,w))+s[-1]<0 for s in constraints):continue
                r=(f(w),w)
                if best is None or best<r:best=r
    return best

def pressure(u,v):
    p=u,v,-F(3,10)
    base=extra(p,True).copy()
    f=2+u+v
    for j,s in [(63,b),(71,g)]:base[j]-=(f-1-f*f/F(73,10)-F(11,80)-F(17,100)*f)*s
    rows=base.copy()
    for _ in range(50):
        y,x,a=sc.solve(rows if len(rows)<93 else [r if i<79 else r-F(1,10**6) for i,r in enumerate(rows)])
        if a>0 and max(sum((rows[j]*h for j,h in y.items()),sc.vec(0)))<0:
            assert max(sum((rows[j]*h for j,h in y.items()),sc.vec(0)))<0
            print('严格排除',p,len(rows),a,flush=True)
            return
        if a>0:break
        assert min(x)>=0 and min(sum(a*b for a,b in zip(x,r)) for r in base)>=0
        cand=[peak(p,x,s) for s in range(2)]
        if max(cand)[0]<=0:
            from joint_rows import values
            check,sides=values(p,True,x)
            for j,(m,s,k,H,W,r,o) in zip((63,71),sides):
                check[j]=H-u*x[12]-(2+u+W)*k-(f-1-f*f/F(73,10))*s
            assert check==[sum(a*b for a,b in zip(x,r)) for r in base]
            assert cand[0][0]>max(peak(p,x,0,e)[0] for e in [0,1])
            print('全折线可行',p,x,cand,flush=True)
            for s in range(2):print('端点对照',s,[peak(p,x,s,e)[0] for e in [0,1,None]])
            return
        for s,(gain,w) in enumerate(cand):
            if gain<=0:continue
            z,T,R,tau=[F((a*10**8).floor(),10**8) for a in w]
            z=max(z,F(1,10**7))
            eps=F(1,10**9)
            a=z,min(z-eps,1-eps,max(eps,T)),min(z-eps,R),tau
            rows.append(sc.V(-gamma(p,[F(i==j) for j in range(15)],s,a,a[1]>tau) for i in range(15)))
    print('未决',p)
if __name__=='__main__':
    first()
    for u,v in [(420,625),(405,875),(445,1000)]:pressure(F(u,1000),F(v,1000))
