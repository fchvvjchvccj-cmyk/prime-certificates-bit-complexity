"""浮点寻找对偶，舍入后使用有理数重验所有列和单形。"""
import sys,json
from pathlib import Path
from functools import lru_cache
from joint_rows import sc,F
from probe_strip import ends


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
    for it in range(20):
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
            for j in range(1,101):
                z=j/10
                cap=min(1,z)-.001
                h=f0*(i+z*q)-e*B*(1+z)
                den=B*(i+q-2*e)
                T=min(cap,max(.001,round(h/den,3))) if den>0 else (cap if h>den*cap/2 else .001)
                R=min(z-.001,max(0,round((A*(i+z*q)-L/2+l*(B-1))/max(1e-10,(B-1)*q),3)))
                gain=z*(Z-l*A-i*u-w*q)-(q*u*z*z+i*w)/2+T*h-den*T*T/2+R*(A*(i+q*z)-L/2+l*(B-1))-(B-1)*q*R*R/2
                more.append((gain,(side,j,round(1000*T),round(1000*R))))
        chosen=[(l,F(j,10),F(u,1000),F(v,1000)) for _,(l,j,u,v) in sorted(more,reverse=True)[:15:5]]
        a.extend(fl(x) for row in sc.forms(p,slant,chosen)[-len(chosen):] for x in row)
        trial+=chosen

    return original(p,slant)


import joint_cover as jc
import joint_parts as jp
original=jc.witness
jp.witness=jc.witness=sc.witness=fast
if __name__=='__main__':
    if len(sys.argv)==2:jc.build(int(sys.argv[1]))
    else:jp.part(int(sys.argv[1]),sys.argv[2])
