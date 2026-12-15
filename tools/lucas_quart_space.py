"""有序主元松弛和按 Chebyshev 系数逐项消去的末门审计。"""
from functools import lru_cache
from collections import Counter

def pivots(n,budget,limit):
    seen=set()
    ans=set()
    def visit(ds,sqs,seq,c):
        if n in ds:
            ans.add(seq)
            return
        if len(seq)>=limit or max(ds)<<min(limit-len(seq),c//2)<n:
            return
        if (seq,sqs,c) in seen:
            return
        seen.add((seq,sqs,c))
        for i in ds:
            for j in ds:
                if i<j or c<2+(i!=j):
                    continue
                # 同次普通乘积不能一概标记为平方，二次余项可能主导相消。
                for cost in ([2,3] if i==j else [3]):
                    if cost>c:
                        continue
                    if cost==2 and i in sqs:
                        init={i+l for l in ds if l<i}
                    else:
                        init={i+j}
                    for z in init:
                        # 六次连续倍增后另一份六十四次项归一相减至多四十八次。
                        top=min(z,49) if z==64 and seq==(2,4,8,16,32,64) else z
                        for d in (range(2,top) if z in ds else [z]):
                            if d not in ds:
                                visit(ds|{d},sqs|{i} if cost==2 else sqs,seq+(d,),c-cost)
    visit({1},frozenset(),(),budget)
    return ans

def allowed(ds,t,square):
    # 列表示积的和差两频。任何未命中且只出现一次的频率，强迫相应列消失。
    from itertools import combinations,combinations_with_replacement
    def test(v):
        edges=list(combinations_with_replacement(v,2))
        cnt=Counter(f for a,b in edges for f in (a+b,b-a) if f not in ds and f)
        if square:
            return cnt[t] and all(j==t or c>=2 for j,c in cnt.items())
        while any(j!=t and c==1 for j,c in cnt.items()):
            for a,b in edges[:]:
                if any(j!=t and cnt[j]==1 for j in (a+b,b-a)):
                    edges.remove((a,b))
                    for j in (a+b,b-a):
                        if cnt[j]:
                            cnt[j]-=1
        return bool(cnt[t])
    d=sorted(ds)
    if not test(d):
        return False
    if not square:
        return True
    return any(test(v) for sz in range(1,len(d)+1) for v in combinations(d,sz))

def spectra(n,budget):
    seqs=pivots(n,budget,budget//2)
    @lru_cache(None)
    def cost(ds,t):
        if not allowed(ds,t,False):
            return 100
        return 2 if allowed(ds,t,True) else 3
    ok=[]
    for seq in seqs:
        c=sum(cost(frozenset((1,)+seq[:i]),t) for i,t in enumerate(seq))
        if c<=budget:
            ok.append(seq)
    print("全频率",n,budget,len(seqs),len(ok),ok[:8],flush=True)
    return ok

if __name__=="__main__":
    for w,g in [(17,6),(17,7),(17,8)]:
        ans=pivots(49,w,g)
        a=Counter(tuple(sorted(v)) for v in ans)
        print(w,g,len(ans),len(a),sorted(a.items())[:12],flush=True)
    assert not spectra(49,17)
    print("完成")
