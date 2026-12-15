"""盲验和固定算术图计费。投影成功后同一次检查供生成端自验。"""
from race_square import *
from pathlib import Path
from ast import literal_eval
from time import process_time_ns
from random import Random
from flint import fmpz

def cases():
    for i in range(12):
        (h,s,kind,ix),n=literal_eval(Path(f"../checkpoints/case{i}").read_text())
        yield i,n,s,h,kind,(3 if kind=='pow' else 5),ix

def width(e):return max(0,e.bit_length()-1)
def cost(e,s,small=False):
    if e==1:return 0
    if s==1:return width(e)+(0 if small else e.bit_count()-1)
    return 2*width(e)+1

def rates(n,s,h,kind,ix,ds):
    P=prod(ds)
    # 重复标签只算一次。三块对前两个输出共享第三块的幂。
    es=sorted(set(P//d for d in ds))
    common=gcd(*es[:2]) if len(es)>=2 else 1
    if len(es)>=2:
        pair=min(cost(es[0],s)+cost(es[1],s),cost(common,s)+
                 cost(es[0]//common,s)+cost(es[1]//common,s))
    else:pair=cost(es[0],s)
    rest=sum(cost(e,s) for e in es[2:])
    top=min(cost(d,s) for d in set(ds))
    checks=pair+rest+top+len(es)-1
    aux=cost(rr(h)*(1<<h)//(2 if kind=="pow" else 4),1 if kind=="pow" else -1,True)+max(ix)
    auxlen=width(rr(h)*(1<<h)//(2 if kind=="pow" else 4))+max(ix)
    p=(n-s)//P
    proj=cost(p,s,True)
    total=aux+proj+checks
    return aux,proj,checks,total,aux+checks,auxlen,width(p),width(P)

def word(n,s,h,kind,a,ix,rng):
    # 有限位批次，只传所选短坐标。负侧保留正表示，防止重复计数。
    b=n.bit_length()
    c=(2*len(ix)+1)+2
    X=b**c
    l=isqrt(X).bit_length()
    k=X.bit_length() if s==1 else 2*l
    num=b.bit_length()**3
    j=(num-1).bit_length()
    diag=rng.getrandbits(k+j-1)
    off=rng.getrandbits(k)
    sel=rng.getrandbits(2*j)
    out=[]
    for i in range(num):
        x=off
        while i:
            m=(i&-i).bit_length()-1
            x^=(diag>>(j-1-m))&((1<<k)-1)
            i&=i-1
        if s==1:
            if 2<=x<=X and fmpz(x).is_prime():out.append((x,0))
        else:
            u=x>>l;v=x%(1<<l)
            d=1 if n%4==3 else 2
            q=u*u+d*v*v
            if u*v and 2<q<=X and fmpz(q).is_prime():out.append((u,v))
    if not out:return 2*k+3*j-1,0,False
    u,v=out[sel%len(out)]
    if s==1:seed=u
    else:seed=2*(u*u-d*v*v)*pow(u*u+d*v*v,-1,n)%n
    return 2*k+3*j-1,len(out),blind(n,s,h,kind,a,ix,seed,False)

def run():
    rng=Random(3001214)
    for i,n,s,h,kind,a,ix in cases():
        assert n%8 in (3,5)
        args=n,s,h,kind,a,ix
        ds,c=plan(*args)
        P=prod(ds)
        aux,pr,t,v,w,ad,pd,td=rates(n,s,h,kind,ix,ds)
        op=pow if s==1 else trace
        begin=process_time_ns()
        for seed in range(2,128):
            z=op(seed,(n-s)//P,n)
            if check(n,s,ds,z):break
        else:raise ValueError(i)
        end=process_time_ns()
        assert blind(*args,seed,False)
        middle=process_time_ns()
        assert blind(*args,z,True)
        last=process_time_ns()
        assert not blind(*args,n,True) and not blind(*args,0,True)
        # 排程固定，自验、失败也走完所有算术门。
        fail=(seed-2)*(pr+t)
        rd=word(*args,rng)
        print(i,n.bit_length(),n%8,seed,c,'APTGX',aux,pr,t,v,w,'fail',fail,
              'both',2*v+fail,v+w+fail,'length',ad,pd,td,'fair',rd,
              'cpu-us',(end-begin)//1000,(middle-end)//1000,(last-middle)//1000,flush=True)

if __name__=='__main__':run()
