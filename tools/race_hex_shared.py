"""固定桶宽的共享平方表与组末共轭。云端对照直接算法并检查错误投影。"""
from race_hex_fixture import fixture,detect
from race_hex import *

def shared(A,j,y,rows,w):
    # 第 i 桶累积底数的 2^(wk) 次幂，符号由分子、分母两列区分。
    A.inverse(y)
    def merge(x,y):
        if x is None:
            return y
        if y is None:
            return x
        return A.mul(x,y)
    h = max(abs(c).bit_length() for r in rows for c in r)
    W = 1<<w
    buckets = {}
    for k in range(0,h,w):
        if k:
            for _ in range(w):
                y = A.mul(y,y)
        for r,a in enumerate(rows):
            for i,c in enumerate(a):
                d = (abs(c)>>k)%W
                if d:
                    key = r,i,c<0,d
                    buckets[key] = merge(buckets.get(key),y)
    out = []
    for r in range(len(rows)):
        frac = []
        for sign in (False,True):
            value = None
            for i in range(6):
                u = v = None
                for d in range(W-1,0,-1):
                    u = merge(u,buckets.get((r,i,sign,d)))
                    v = merge(v,u)
                if v is not None:
                    value = merge(value,A.sig(v,i*j))
                    A.steps["rotate"] += int(i!=0)
            frac.append(ONE if value is None else value)
        out.append(frac)
    A.steps["tower"] += max(0,w*((h-1)//w))
    return out

def run():
    n = fixture()
    parts = detect(n)
    M = prod(parts)
    L,drops = prepare(n,parts)
    B = Lattice(n,tuple(v//u for v,u in zip(phi(n),parts)))
    j = direction(n,13)
    A = Algebra(n,13)
    ys = generate(A,j,parts)
    assert verify(A,j,ys,(L,drops))
    for w in (1,2,3,4):
        A.steps.clear()
        for a,y in zip((3,4),ys):
            (u,v), = shared(A,j,A.red(sub(X,con(a))),B.projection(),w)
            assert A.mul(u,A.inverse(v))==y
        gen = A.steps.copy()
        A.steps.clear()
        flags = [n]*len(drops)
        for y in ys:
            vs = shared(A,j,y,L.tests+drops,w)
            assert all(u==v for u,v in vs[:3])
            for i,(u,v) in enumerate(vs[3:]):
                flags[i] = gcd(flags[i],*sub(u,v))
        assert all(x==1 for x in flags)
        print("buckets",w,dict(gen),dict(A.steps))
    # 对照独立二进幂。基数从最高非零位开始。
    def bill(e):
        return e.bit_length()-1+e.bit_count()-1
    scalar = 2*(6+bill(n)+bill(M)+sum(bill(M//p) for p in factors(M)))
    print("external binary",scalar,"projection binary",2*(6+bill((n**6-1)//M)))
    # 不许把非完整格与非零坐标当作认证。
    A = Algebra(35,0)
    assert sub(con(6),ONE)==con(5) and gcd(5,35)>1
    assert not verify(A,1,(con(6),),prepare(35,(2,1,1,1)))
    print("guards OK")

if __name__=="__main__":
    run()
