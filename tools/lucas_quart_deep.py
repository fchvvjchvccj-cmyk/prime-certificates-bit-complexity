"""逐空间向前扩展。频率图不对称截枝，从未假设中途交付七倍迹。"""
from itertools import combinations_with_replacement,combinations
from collections import Counter

def solve(n,budget):
    seen={}
    count=Counter()
    def search(ds,c):
        if n in ds:
            return []
        if seen.get(ds,-1)>=c:
            return None
        seen[ds]=c
        count[c]+=1
        top=max(ds)
        if c<2 or (top<<(c//2))<n:
            return
        edges=[(a+b,b-a) for a,b in combinations_with_replacement(sorted(ds),2)]
        # 一个二分连通分量的带符号和为零，若没有已知端点就不可能单独增加一个频率。
        adj={}
        for a,b in edges:
            adj.setdefault(a,[]).append(b)
            adj.setdefault(b,[]).append(a)
        left=set(adj)
        free=set()
        while left:
            z=left.pop()
            color={z:1}
            todo=[z]
            hit=False
            while todo:
                x=todo.pop()
                if x==0 or x in ds:
                    hit=True
                for y in adj[x]:
                    if y not in color:
                        color[y]=-color[x]
                        todo.append(y)
                        left.remove(y)
                    elif color[y]==color[x]:
                        hit=True
            if hit:
                free.update(color)
        for t in sorted(free-ds-{0},reverse=True):
            rest=c-2
            if t!=n and (rest<2 or (max(top,t)<<(rest//2))<n):
                continue
            # 平方的两个最高非零频率没有其他来源。去掉常数以后再逐支撑检查。
            sq=t%2==0 and t//2 in ds
            if not sq:
                for i in ds:
                    if 2*i not in ds or 2*i<t:
                        continue
                    for j in ds:
                        if j>=i or i+j<t or (i+j!=t and i+j not in ds):
                            continue
                        small=[l for l in ds if l<j]
                        for sz in range(len(small)+1):
                            for w in combinations(small,sz):
                                cols=tuple(sorted(w+(j,i)))
                                a=Counter(k for x,y in combinations_with_replacement(cols,2)
                                          for k in (x+y,y-x) if k and k not in ds)
                                if a[t] and all(k==t or v>=2 for k,v in a.items()):
                                    sq=True
                                    break
                            if sq:
                                break
                        if sq:
                            break
                    if sq:
                        break
            if not sq:
                rest-=1
            if rest>=0:
                path=search(ds|{t},rest)
                if path is not None:
                    return [t]+path
    w=search(frozenset({1}),budget)
    print(n,budget,len(seen),count,w,flush=True)
    return w
if __name__=="__main__":
    for n,c in [(49,17),(49,18),(343,26)]:
        result=solve(n,c)
        assert (result is not None)==(c==18)
