"""全 294 维双模整格。先保存精确三角基，再独立尝试约化。"""
from math import comb,prod
from time import perf_counter
from pathlib import Path
import json
from flint import fmpz_mat

def matrix():
    # 1701 的列权均为一，含有重复素因子。
    n,M,P,a,b=1701,425,4,4,5
    pts=[(i,j) for j,w in enumerate(list(range(17,29))+[24]) for i in range(w)]
    N,C=n**a,M**b
    z=pow(P,-1,N)
    w=pow(P,-1,C)
    e=N*pow(N,-1,C)
    rows=[]
    for i,j in pts:
        h=min(i,j)
        pivot=n**max(a-h,0)*M**max(b-i,0)
        row=[]
        for x,y in pts[:len(rows)]:
            if y>j:raise AssertionError
            diff=j-y
            val=0
            if diff<=h and x<=i-diff:
                val=comb(h,diff)*comb(i-diff,x)*pow(z,i+diff-x,N)
            sec=comb(i,x)*pow(w,i-x,C) if j==y and x<=i else 0
            row.append((val+(sec-val)*e)*pivot%(N*C))
        row.append(pivot)
        for k in range(len(rows)-1,-1,-1):
            h=rows[k][k]
            q=(row[k]+h//2)//h
            if q:
                for l in range(k+1):row[l]-=q*rows[k][l]
        rows.append(row)
    return [r+[0]*(len(pts)-len(r)) for r in rows]

def run():
    dst=Path("checkpoints/matrix294.json")
    if not dst.exists():
        rows=matrix()
        dst.with_suffix(".tmp").write_text(json.dumps(rows))
        dst.with_suffix(".tmp").replace(dst)
    rows=json.loads(dst.read_text())
    assert len(rows)==294
    assert prod(r[i] for i,r in enumerate(rows))==1701**280*425**195
    assert all(not any(r[i+1:]) for i,r in enumerate(rows))
    target=21**4*5**5
    assert all(sum(row)%target==0 for row in rows)
    print("整基",len(rows),target,max(abs(x).bit_length() for r in rows for x in r),flush=True)
    start=perf_counter()
    A=fmpz_mat(rows)
    L,U=A.lll(transform=True,delta=.8,eta=.501)
    assert U*A==L
    short=[i for i,r in enumerate(L.tolist()) if 0<sum(map(abs,r))<target]
    assert all(sum(L.tolist()[i])==0 for i in short)
    if short:
        i=short[0]
        Path("checkpoints/short294.json").write_text(json.dumps([[int(x) for x in B.tolist()[i]] for B in (L,U)]))
    print("严格短行",len(short),perf_counter()-start,flush=True)

if __name__=="__main__":run()
