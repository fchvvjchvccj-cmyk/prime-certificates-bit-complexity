"""第四十二轮，连续薄层的投影证书。浮点只选参数，最终重做有理规划。"""
import sys,json
from pathlib import Path
from functools import lru_cache
from joint_rows import sc,F
from probe_strip import ends


def start(i):
    g=i//24
    def tri(d):
        if g:return ends(d)[g]
        return [(F(x,100),F(y,100),-d) for x,y in [(25,50),(81,50),(25,100)]]
    r=i//8%3
    return sc.descend(tri(F(1,100))[:r+1]+tri(F(1,10))[r:],format(i%8,'03b')),g!=1

def fl(x):
    return int(x.numerator)/int(x.denominator)

@lru_cache(None)
def witness(p,slant):
    u,v,t=map(fl,p)
    B=7-t
    A=1+u
    f=1+A+v
    trial=[]
    for it in range(17):
        y,x,s=sc.solve(sc.forms(p,slant,trial))
        if s>0 and it>=4:return tuple(trial),tuple(y.items())
        q,m,n,b,g,k,H,K,L=map(fl,x[:9])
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
                more.append((gain,(side,F(j,10),F(round(1000*T),1000),F(round(1000*R),1000))))
        chosen=[w for _,w in sorted(more,reverse=True)[:24:8] if w not in trial]
        if not chosen:break
        trial+=chosen

    return old(p,slant)

old=sc.witness
sc.witness=witness
def build(i):
    dest=Path(f'checkpoints/joint-{i}.json')
    if dest.exists():return
    S,slant=start(i)
    leaves=[]
    def rec(U,path):
        s=sc.proof(U,slant)
        if s:
            leaves.append(path)
            return s
        assert len(path)<36
        return min(rec(V,path+str(j)) for j,V in enumerate(sc.child(U)))
    score=rec(S,'')
    cert=[]
    for p in sorted({p for path in leaves for p in sc.descend(S,path)}):
        tr,y=witness(p,slant)
        cert.append([list(map(str,p)),[list(map(str,w)) for w in tr],[[h,str(a)] for h,a in y]])
    tmp=dest.with_suffix('.tmp')
    tmp.write_text(json.dumps([leaves,str(score),cert]))
    tmp.replace(dest)
    print(i,len(leaves),fl(score),flush=True)
if __name__=='__main__':build(int(sys.argv[1]))
