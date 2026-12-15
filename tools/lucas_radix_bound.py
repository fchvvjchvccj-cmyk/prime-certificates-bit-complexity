"""次数空间松弛，允许碰撞产生任意较低新主元。"""
from functools import lru_cache

def reach(target,cost):
    @lru_cache(None)
    def go(ds,b,sqs):
        if target in ds:
            return ()
        if (ds[-1]<<(b//2))<target:
            return None
        for i in reversed(ds):
            for j in reversed(ds):
                if j>i or b<2+(j!=i):
                    continue
                if i==j and i in sqs:
                    opts={i+l for l in ds if l<i}
                    for z in opts.intersection(ds):
                        opts=opts.union(range(2,z))
                else:
                    opts=[i+j] if i+j not in ds else range(i+j-1,1,-1)
                for d in opts:
                    if d in ds:
                        continue
                    tail=go(tuple(sorted((*ds,d))),b-2-(j!=i),sqs|{i} if i==j else sqs)
                    if tail is not None:
                        return ((i,j,d),)+tail
    v=go((1,),cost,frozenset())
    print(target,cost,v,go.cache_info(),flush=True)
    go.cache_clear()
    return v

if __name__=="__main__":
    for h in range(1,4):
        for c in range(2*(7**h).bit_length()-2,9*h+1):
            if reach(7**h,c):
                break
