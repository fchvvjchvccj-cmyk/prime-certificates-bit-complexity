"""仅在 B 从 7 向外增加的新薄层构造覆盖，不改旧证书。"""
from flint import fmpq as F
from itertools import combinations_with_replacement as comb
from pathlib import Path
import json,sys
from slant_cover import witness,proof,child,descend

def ends(d):
    O=(F(1,4),F(0),-d)
    X=((1+d)/2,F(0),-d)
    Y=(F(1,4),F(1,2)+d,-d)
    I=((1+d)/3,F(0),-d)
    J=(F(1,4),F(1,4)+d,-d)
    a=(F(1,4),F(1,2),-d)
    b=(F(25,48)+4*d/3,F(1,2),-d)
    c=(F(1,4),F(29,32)+2*d,-d)
    return [[a,b,c],[O,I,J],[I,J,Y],[I,X,Y]]

def initial(i,d):
    g=i//24
    r=i//8%3
    S=ends(F(0))[g][:r+1]+ends(d)[g][r:]
    return descend(S,format(i%8,"03b")),g!=1

def extend(i,d):
    dest=Path(f"checkpoints/strip-{d.denominator}-{i}.json")
    if dest.exists():return
    S,slant=initial(i,d)
    leaves=[]
    def rec(U,path):
        s=proof(U,slant)
        if s:
            leaves.append(path)
            return s
        assert len(path)<38
        return min(rec(V,path+str(j)) for j,V in enumerate(child(U)))
    score=rec(S,"")
    cert=[]
    for p in sorted({p for path in leaves for p in descend(S,path)}):
        trial,y=witness(p,slant)
        cert.append([list(map(str,p)),[list(map(str,w)) for w in trial],[[h,str(a)] for h,a in y]])
    tmp=dest.with_suffix(".tmp")
    tmp.write_text(json.dumps([leaves,str(score),cert]))
    tmp.replace(dest)
    print(i,len(leaves),score,flush=True)
if __name__=="__main__":extend(int(sys.argv[2]),F(1,int(sys.argv[1])))
