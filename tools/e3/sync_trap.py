"""浮点寻找对偶，舍入后使用有理数重验所有列和单形。"""
import sys,json
from pathlib import Path
from functools import lru_cache
from joint_rows import sc,F
from joint_rows import m,n,b,g,k,H,K,L,M
old=sc.forms
def forms(p,slant,trial):
    rows=old(p,slant,[])
    u,v,t=p
    B=7-t
    c,A=B-1,1+u
    f=2+u+v
    for side,z,T,R in trial:
        if side<2:
            rows.append(old(p,slant,[(side,z,T,R)])[-1])
            continue
        l,e,Z,w=(b,k,H,v) if side==2 else (g,1-k,H+B-f-k*B,B-f-1-A)
        i=M-l
        a=z+1
        rows.append(-((z+F(1,2))*(Z-l*A)+(i+a)*((1+A+w)*T+A*R)
            -i*(u*z+(u+w)/2)-(u*a*a/2+w*a)
            -B*((i+1-e)*T*T/2+e*T*a)-c*R*R/2-(L/2-c*l)*R))
    return rows
sc.forms=forms


def fl(x):
    return int(x.numerator)/int(x.denominator)

import ctypes as ct
from array import array
solve=ct.CDLL('./tmp/lp.so').propose
@lru_cache(None)
def fast(p,slant):
    u,v,t=map(fl,p)
    B=7-t
    A=1+u
    f=1+A+v
    trial=[]
    base=sc.base(p,slant)
    a=array('d',(fl(x) for row in base for x in row))
    for it in range(30):
        x=(ct.c_double*16)(1)
        w=(ct.c_double*260)()
        if not solve(len(a)//15,(ct.c_double*len(a)).from_buffer(a),x,w):break
        q,m,n,b,g,k,H,K,L=x[:9]
        if x[15]>1e-10 and it>=9:
            # 舍入后直接验证每一列。若发现失败，则改用原有精确规划。
            y=[];tr=[]
            for i,h in enumerate(w):
                if h<=1e-12:continue
                j=i
                if i>=len(base):
                    j=len(base)+len(tr)
                    tr.append(trial[i-len(base)])
                y.append((j,F(int(h*10**13),10**13)))
            rows=sc.forms(p,slant,tr)
            if sum(v for _,v in y)<=1 and max(sum((rows[i]*v for i,v in y),sc.vec(0)))<0:
                return tuple(tr),tuple(y)
            break
        more=[]
        for side,i,l,e,Z,w,f0 in [(0,m,b,k,H,v,f),(1,n,g,q-k,H+(B-f)*q-k*B,B-f-1-A,B-f)]:
            for j in range(1,81):
                z=j/10
                cap=min(1,z)-.001
                h=f0*(i+z*q)-e*B*(1+z)
                den=B*(i+q-2*e)
                T=min(cap,max(.001,round(h/den,3))) if den>0 else (cap if h>den*cap/2 else .001)
                R=min(z-.001,max(0,round((A*(i+z*q)-L/2+l*(B-1))/max(1e-10,(B-1)*q),3)))
                gain=z*(Z-l*A-i*u-w*q)-(q*u*z*z+i*w)/2+T*h-den*T*T/2+R*(A*(i+q*z)-L/2+l*(B-1))-(B-1)*q*R*R/2
                more.append((gain,(side,j,round(1000*T),round(1000*R))))
                t0=x[12]-l
                a0=z+1
                h=f0*(t0+a0*q)-e*B*a0
                den=B*(t0+q-e)
                T=min(cap,max(.001,round(h/den,3))) if den>0 else (cap if h>den*cap/2 else .001)
                R=min(z-.001,max(0,round((A*(t0+a0*q)-L/2+l*(B-1))/max(1e-10,(B-1)*q),3)))
                gain=(z+.5)*(Z-l*A)-t0*(u*z+(u+w)/2)-q*(u*a0*a0/2+w*a0)+T*h-den*T*T/2+R*(A*(t0+q*a0)-L/2+l*(B-1))-(B-1)*q*R*R/2
                more.append((gain,(side+2,j,round(1000*T),round(1000*R))))
        chosen=[(l,F(j,10),F(u,1000),F(v,1000)) for _,(l,j,u,v) in sorted(more,reverse=True)[:20:4]]
        a.extend(fl(x) for row in sc.forms(p,slant,chosen)[-len(chosen):] for x in row)
        trial+=chosen

    # 病态顶点改用有理规划，在每个分支单独选择参数。
    for turn in range(32):
        rows=sc.forms(p,slant,trial)
        yy,xx,score=sc.solve(rows)
        if score>0:return tuple(trial),tuple(yy.items())
        q,m,n,b,g,k,H,K,L,_,_,_,M=map(fl,xx[:13])
        candidates=[]
        for side,i,l,e,Z,w,f0 in [(0,m,b,k,H,v,f),(1,n,g,q-k,H+(B-f)*q-k*B,B-f-1-A,B-f)]:
            for inc in (0,1):
                i0=M-l if inc else i
                best=(-1e300,())
                for j in range(1,601):
                    z=j/40
                    a0=z+inc
                    h=f0*(i0+a0*q)-e*B*(1+z)
                    den=B*(i0+q-(2-inc)*e)
                    cap=min(1,z)-.0001
                    T=min(cap,max(.0001,round(h/den,4))) if den>0 else (cap if h>den*cap/2 else .0001)
                    R=min(z-.0001,max(0,round((A*(i0+a0*q)-L/2+l*(B-1))/max(1e-10,(B-1)*q),4)))
                    gain=(z+inc/2)*(Z-l*A)-i0*(u*(z+inc/2)+w/2)-q*(u*a0*a0/2+w*a0)+T*h-den*T*T/2+R*(A*(i0+q*a0)-L/2+l*(B-1))-(B-1)*q*R*R/2
                    if gain>best[0]:best=(gain,(side+2*inc,j,round(T*10000),round(R*10000)))
                val,(side0,j,hh,rr)=best
                item=(side0,F(j,40),F(hh,10000),F(rr,10000))
                if item not in trial and val>0:candidates.append(item)
        if not candidates:break
        trial+=candidates
    raise ValueError(p,list(map(fl,xx)))


import joint_cover as jc
import joint_parts as jp
original=jc.witness
jp.witness=jc.witness=sc.witness=fast
if __name__=='__main__':
    for d in map(int,sys.argv[1:]):
        for u,v in [(40,35),(41,50),(45,50),(40,40),(37,35),(40,50),(50,50),(47,25),(44,30),(45,30),(48,50),(50,20),(43,50),(35,50)]:
            if v<50 and 2*u+v>100+d:continue
            p=(F(u,100),F(v,100),-F(d,100))
            try:
                tr,y=fast(p,3*u+v>=100+d)
                rows=sc.forms(p,3*u+v>=100+d,tr)
                print(d,u,v,fl(-max(sum((rows[i]*a for i,a in y),sc.vec(0)))),flush=True)
            except ValueError as err:print('待查',d,u,v,[round(x,5) for x in err.args[1]],flush=True)
