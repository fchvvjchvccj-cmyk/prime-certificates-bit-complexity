"""从 7.12 覆盖到 7.20。保留旧证书格式，梯形在验证端独立计算。"""
import sys
from itertools import combinations_with_replacement
from pathlib import Path
i=int(sys.argv[2])
assert 0<=i<168
if sys.argv[1]=='make':
    from sync_trap import jc,sc,F
    from probe_strip import ends
    from joint_rows import extra,m,n,b,g,M,L,H
    def start(i):
        g0=i//24
        def tri(d):
            if g0 in [1,2,3]:return ends(d)[g0]
            vertices={0:[(25,50),(85,50),(25,100)],4:[(25,100),(60,100),(25,135)],
                      5:[(25,100),(60,100),(85,50)],6:[(100,0),(110,0),(100,20)]}
            return [(F(x,100),F(y,100),-d) for x,y in vertices[g0]]
        r=i//8%3
        return sc.descend(tri(F(3,25))[:r+1]+tri(F(1,5))[r:],format(i%8,'03b')),g0!=1
    jc.start=start
    if i//24==4:
        def other(p,sl):
            rows=extra(p,sl).copy()
            u,v,t=p
            rows[29]=m+H-b*(1+u)-(m+1+b-g-n)/2-L/2+b*(6-t)
            rows[64]=H+M+(4-t-u)*b-L/2
            return rows
        sc.base=other
    jc.build(i)
elif sys.argv[1]=='check':
    import joint_verify as v
    from joint_verify import Q,chk,Matrix,polar,pairs,split,json
    def face(group,d):
        if group in [1,2,3]:return v.face(group,d)
        a=Q(1,4)
        h=Q(1,2)
        r=Q(3,5)
        pts={0:[(a,h),(r+a,h),(a,1)],4:[(a,1),(r,1),(a,1+r-a)],
             5:[(a,1),(r,1),(r+a,h)],6:[(1,0),(Q(11,10),0),(1,Q(1,5))]}
        return [(Q(x),Q(y),-d) for x,y in pts[group]]
    if i//24==4:
        def val(p,sl,x):
            rows,sides=v.values(p,sl,x)
            q,m,n,b,g,k,H,K,L,h,J,e,M,r,a=x
            u,w,t=p
            rows[29]+=(m+q+b-g-n)*(w-1)/2
            rows[64]+=(w-1)*b
            return rows,sides
        chk.values=val
    def read(sl,tr,y):
        assert all(a>=0 for _,a in y)
        data=[]
        for (u,v0,t),basis in zip(chk.points,chk.base(sl)):
            B=7-t
            A=1+u
            row=[]
            for j,(xs,sides) in enumerate(basis):
                assert len(xs)==79
                q,L,M=[Q(j==k) for k in (0,8,12)]
                total=Q(0)
                for idx,wgt in y:
                    assert 0<=idx<79+len(tr)
                    if idx<79:value=xs[idx]
                    else:
                        s,z,T,R=tr[idx-79]
                        inc=int(s)//2
                        m,b,k,H,W,_,_=sides[int(s)%2]
                        right=M-b if inc else m
                        top=z+inc
                        area=z+Q(inc,2)
                        target=(q*top+right)*(T*(2+u+W)+R*A)
                        cols=q*top*(W+u*top/2)+right*(area*u+W/2)
                        nloss=(q+right)*T*T/2+k*(T*(1+z)-(2-inc)*T*T/2)
                        closs=(B-1)*q*R*R/2+R*(L/2-(B-1)*b)
                        value=cols+B*nloss+closs-target-area*(H-b*A)
                    total+=wgt*value
                row.append(total)
            data.append(row)
        return chk.inverse*Matrix(data)

    g,k=divmod(i,24)
    l,b=divmod(k,8)
    S=[face(g,Q(1,5) if r>l else Q(3,25))[r-int(r>l)] for r in range(4)]
    for bit in f'{b:03b}':S=split(S,bit)
    leaves,expected,cert=json.loads(Path(f'checkpoints/joint-{i}.json').read_text())
    data={}
    for p,tr,y in cert:
        ys=[(a,Q(w)) for a,w in y]
        assert sum(w for _,w in ys)<=1
        trial=[tuple(map(Q,t)) for t in tr]
        for side,z,h,r in trial:assert side in [0,1,2,3] and 0<h<min(z,1) and 0<=r<z
        data[tuple(map(Q,p))]=read(g!=1,trial,ys)
    paths=sorted(leaves)
    assert paths and len(set(paths))==len(paths)
    assert all(not v.startswith(u) for u,v in zip(paths,paths[1:]))
    assert sum(Q(1,2**len(p)) for p in paths)==1
    best=Q(1)
    for path in paths:
        T=S
        for bit in path:
            assert bit in '01'
            T=split(T,bit)
        tab={}
        V=Matrix([polar(T[j],T[k]) for j,k in pairs])
        for r,p in enumerate(T):
            for (j,k),row in zip(pairs,(V*data[p]).tolist()):tab[r,j,k]=tab[r,k,j]=row
        for a,b,c in combinations_with_replacement(range(4),3):
            best=min(best,-max(sum(t) for t in zip(tab[a,b,c],tab[b,a,c],tab[c,a,b]))/3)
    assert best==Q(expected) and best>0
    print(i,len(paths),best,flush=True)
