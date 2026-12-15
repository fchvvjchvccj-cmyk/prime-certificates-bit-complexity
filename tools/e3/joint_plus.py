"""在原覆盖上继续推进至 7.12。证书和重验各自建立截面。"""
import sys
from pathlib import Path

if sys.argv[1]=='make':
    from joint_fast import jc,sc,F
    from probe_strip import ends
    def start(i):
        g=i//24
        def tri(d):
            if g==4 and Path('narrow').exists():return [(F(x,100),F(y,100),-d) for x,y in [(25,100),(30,100),(25,105)]]
            if g==4:return [(F(x,100),F(y,100),-d) for x,y in [(25,100),(56,100),(25,131)]]
            if g==6:return [(F(x,100),F(y,100),-d) for x,y in [(100,0),(106,0),(100,12)]]
            if g==5:return [(F(x,100),F(y,100),-d) for x,y in [(25,100),(56,100),(81,50)]]
            if g:return ends(d)[g]
            return [(F(x,100),F(y,100),-d) for x,y in [(25,50),(81,50),(25,100)]]
        r=i//8%3
        return sc.descend(tri(F(1,100) if g>=4 and not Path('narrow').exists() else F(1,10))[:r+1]+tri(F(3,25))[r:],format(i%8,'03b')),g!=1
    jc.start=start
    i=int(sys.argv[2])
    if 96<=i<120:
        from joint_rows import extra,m,n,b,g,M,L,H
        def other(p,sl):
            rows=extra(p,sl).copy()
            u,v,t=p
            rows[29]=m+H-b*(1+u)-(m+1+b-g-n)/2-L/2+b*(6-t)
            rows[64]=H+M+(4-t-u)*b-L/2
            return rows
        sc.base=other
    jc.build(i)
else:
    import joint_verify as v
    from joint_verify import Q,chk
    f=v.face
    def face(g,t):
        d=(Q(1,100) if g>=4 and not Path('narrow').exists() else Q(1,10)) if t==Q(1,100) else Q(3,25)
        if g==4 and Path('narrow').exists():return [(Q(1,4),Q(1),-d),(Q(3,10),Q(1),-d),(Q(1,4),Q(21,20),-d)]
        if g==4:return [(Q(1,4),Q(1),-d),(Q(14,25),Q(1),-d),(Q(1,4),Q(131,100),-d)]
        if g==6:return [(Q(1),Q(0),-d),(Q(53,50),Q(0),-d),(Q(1),Q(3,25),-d)]
        if g==5:return [(Q(1,4),Q(1),-d),(Q(14,25),Q(1),-d),(Q(81,100),Q(1,2),-d)]
        return f(g,d)
    v.face=face
    i=int(sys.argv[2])
    if 96<=i<120:
        def val(p,sl,x):
            rows,sides=v.values(p,sl,x)
            q,m,n,b,g,k,H,K,L,h,J,e,M,r,a=x
            u,w,t=p
            rows[29]+=(m+q+b-g-n)*(w-1)/2
            rows[64]+=(w-1)*b
            return rows,sides
        chk.values=val
    v.check(i)
