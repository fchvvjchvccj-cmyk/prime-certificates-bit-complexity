"""穷举差分链与次数上界。双亲的差也要已经可用。"""
from functools import lru_cache


def search(n,budget,limit,kind):
    seen=0
    def go(values,depths):
        nonlocal seen
        seen+=1
        left=budget+1-len(values)
        if values[-1]==n:
            return values,depths
        if values[-1]<<left<n or left==0:
            return None
        choices={}
        for i,x in enumerate(values):
            for j in range(i+1):
                y=values[j]
                z=x+y
                if z<=values[-1] or z>n or z<<(left-1)<n:
                    continue
                if kind=="diff" and x!=y and x-y not in values:
                    continue
                d=1+max(depths[i],depths[j])
                if d>limit or (x!=y and kind=="diff" and depths[values.index(x-y)]>d):
                    continue
                choices[z]=min(d,choices.get(z,limit+1))
        for z in sorted(choices,reverse=True):
            v=go(values+(z,),depths+(choices[z],))
            if v:
                return v
        return None
    out=go((1,),(0,))
    return out,seen


@lru_cache(None)
def balanced(n):
    if n<=1:
        return set()
    return {n}|balanced(n//2)|balanced(n-n//2)


def cap(depth,budget):
    # 每层最多保存各费用下未被坐标支配的奇偶最大值对。允许差节点同层。
    states={0:{(1,0)}}
    for _ in range(depth):
        raw={}
        for extra,s in states.items():
            for o,e in s:
                for m in range(budget-depth-extra+2):
                    x=o+min(e,2*m*o)
                    if m:
                        raw.setdefault(extra+m-1,set()).add((x,e))
                    if extra+m<=budget-depth:
                        raw.setdefault(extra+m,set()).add((x,2*max(o,e)))
                    if 2*m*o>=e:
                        break
        states={}
        for j,s in raw.items():
            prev=-1
            for o,e in sorted(s,reverse=True):
                if e>prev:
                    states.setdefault(j,set()).add((o,e))
                    prev=e
    return max(o for s in states.values() for o,_ in s)


if __name__=="__main__":
    for h in range(1,13):
        n=7**h
        d=n.bit_length()
        print("容量",h,n,[(u,max(cap(i,u) for i in range(d,3*h+1))) for u in (4*h-1,4*h)],
              "最浅",d,[(u,cap(d,u)) for u in range(4*h-1,4*h+5)])
    assert cap(17,26)==104625
    for h in range(2,7):
        n=7**h
        print("对半",h,len(balanced(n)),sorted(balanced(n)),flush=True)
        if h<=4:
            print("严格递增差分",h,search(n,4*h-1,3*h,"diff"),flush=True)
    for n in (197,211,49,343):
        for w in range(n.bit_length()-1,16):
            r,count=search(n,w,w,"diff")
            if r:
                print("最短递增",n,r,count,flush=True)
                break
            print("无解",n,w,count,flush=True)
