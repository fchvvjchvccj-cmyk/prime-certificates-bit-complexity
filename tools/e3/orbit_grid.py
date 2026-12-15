"""用整数单位扫描全部次数。每条方案用同一参数检查整个小格，负数仅为未覆盖。"""
from pathlib import Path
from itertools import product
from fractions import Fraction
from collections import Counter

S=100000
Z=100
D=8*Z**2*S

def bound(p,q,t,B,u,U,w,W,mode):
    # u、w 分别取上下端点，B 为上界。原曲线斜率和联合斜率均非负。
    a=S+u
    c=B-S
    m=p+2*q-t
    G=max(0,t-q)*S
    loss=0
    if mode=='simple':
        G=max(G,a+2*w+S-p*U)
        loss=S+a+2*w
    if mode=='heavy':
        G=max(G,2*a+2*w+S-p*U)
    L=min(2*(p*(S+U)+G),p*(S+U)+G+q*c-loss)
    best=(-10**30,'',0,0)
    for T in range(4,201,4):
        z=max((4*T*Z+T*T+4*Z-1)//(4*Z), (Z*(G-q*W)+T*a*q)//(q*U))
        val=8*Z*z*(G-q*W)-4*(q*U*z*z+p*W*Z**2)+8*T*a*(p*Z+q*z)-2*c*q*T*T-L*(4*T*Z+T*T)
        best=max(best,(val,'C',z,T))
    F=2*(G+q*(2*S-W)-t*S)
    for J in range(0,501,5):
        z=max(2*J,51,(Z*F+4*J*a*q)//(4*q*U))
        e=(q-t)*(c if q>=t else (536000 if B==650000 else 9*S//2+2*u+w))+L
        val=4*Z*z*F-8*q*U*z*z+8*J*(a*(m*Z+2*q*z)-Z*e)-8*c*q*J*J
        gap=(6*S+2*u+2*w-B) if mode=='one' else 0
        V=(B-5*S-2*u-w) if mode=='one' else S+W
        b=m*(2*S+u+V)-q*B
        t0=min(50,max(1,(Z*b-q*z*gap)//(B*m)))
        add=max((8*(t0*Z*b+q*z*gap*(Z-t0))-4*m*(B*t0*t0+Z**2*V),t0) for t0 in (t0,t0+1 if t0<50 else t0))
        best=max(best,(val+add[0],'R'+str(add[1]),z,J))
    return best

def run(B,lo,hi,h,top,end,one=False):
    rows=[]
    for q in range(1,h+1):
        for p,t in product(range(1,top+1),range(2*q+1)):
            modes=['base']
            if not end:
                if q==1:
                    modes=['one']
                elif t==2:
                    modes=['one','simple','heavy']
            if one:
                modes=['one']
            for mode in modes:
                if mode=='simple' and p in (6,7):continue
                def cover(u,U,w,W,level):
                    if 2*u+w>hi:
                        return
                    U=min(U,(hi-w+1)//2)
                    W=min(W,hi-2*u)
                    score=bound(p,q,t,B,u,U,w,W,mode)
                    if score[0]<=D//10000 and level>0:
                        x=(u+U)//2
                        y=(w+W)//2
                        for i,j in [(u,x),(x,U)]:
                            for l,r in [(w,y),(y,W)]:
                                cover(i,j,l,r,level-1)
                    else:
                        rows.append((p,q,t,mode,u,U,w,W,*score))
                cover(lo,(hi+1)//2,0,hi-2*lo,3 if end and not one else 7)
    bad=[r for r in rows if r[8]<=0]
    print(B,len(rows),len(bad),len(set(r[:3] for r in bad)),Counter(r[9][0] for r in rows),Fraction(min(r[8] for r in rows),D))
    print(sorted(bad or rows,key=lambda x:x[8])[:3])
    if bad:print(sorted(set(r[:4] for r in bad))[:25])
    out=Path('logs')/('table-'+str(B)+('-one' if one else ''))
    out.write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
    return bad

if __name__=='__main__':
    assert not run(637000,32800,87000,2,16,False)
    run(650000,30000,101563,4,24,True)
    assert not run(650000,30000,101563,4,24,True,True)
