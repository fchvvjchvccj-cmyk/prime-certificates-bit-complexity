"""分档比较。对照素性只用于离线选例和复核。"""
from delta_gate import *
from sync_gate import repair
from flint import fmpz
from pathlib import Path
import json,sys,resource,time

def sample(b,j):
    if not j:
        data=json.loads(Path(f'../work43/checkpoints/global-{b}.json').read_text())
        return data['n'],data['word']
    for i in range(3,500000,2):
        M=(1<<(b-1-j))+i
        n=(M<<j)-1
        if i%(1<<j) not in (1,(1<<j)-1) and fmpz(M).is_prime() and fmpz(n).is_prime():
            w,_=repair(n,0,1<<j,[2],200)
            if w:return n,w
    raise ValueError('选例预算')

def choose(n,d,cap=110000):
    P=(n+1)&-(n+1)
    b=n.bit_length()
    j=P.bit_length()-1
    ps=list(primes(cap))
    gs=[p for p in ps if p%4==1]
    best=None
    # 在普通候选批次内二分高斯前缀，按实际指数位宽预估，验证时重新计数。
    cache={}
    for i in [32,48,64,96,128,160,192,256,320,384,448,512,640,768,896,1024,1280,1536,2048,2560,3072,4096,6144,8192]:
        if i>len(ps) or (best and i>best[0]):break
        u=counts(ps[:i],b,d,False)
        l,r=0,len(gs)+1
        while l+1<r:
            k=(l+r)//2
            if k not in cache:cache[k]=counts(gs[:k],b,d,True)
            m=margin(n,P,P,u,cache[k],ps[i-1])
            if clears(m):r=k
            else:l=k
        if r>len(gs):continue
        both=sum(p<=ps[i-1] for p in gs[:r])
        score=i+2*r-both
        opt=(score,ps[i-1],gs[r-1],j)
        best=min(best,opt) if best else opt
    return best

def run(b,j,d):
    path=Path(f'checkpoints/sample-{b}-{j}-{d}.json')
    if path.exists():
        data=json.loads(path.read_text())
        n,word,plan=data['n'],data['word'],data['plan']
    else:
        n,word=sample(b,j)
        plan=choose(n,d)
    p=(n+1)&-(n+1)
    assert fmpz(n).is_prime() and fmpz((n+1)//p).is_prime()
    if not plan:
        print('预算内未覆盖',b,j,d,n,flush=True)
        return
    _,a,c,s=plan
    out=[]
    for share in [True,False]:
        t=time.perf_counter()
        status,r=verify(n,word,a,c,s,d,share)
        assert status=='素数'
        out.append(dict(r))
        print(b,j,d,a,c,s,share,round(time.perf_counter()-t,5),resource.getrusage(0).ru_maxrss,dict(r),flush=True)
    data2=dict(n=n,word=word,plan=list(plan),results=out)
    if path.exists():assert data==data2
    else:
        tmp=path.with_suffix('.part')
        tmp.write_text(json.dumps(data2))
        tmp.replace(path)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
