"""同一输入比较同步深度、底数方向和有号普通计数。"""
from delta_gate import *
from delta_test import direct
from delta_pair import combined
from time import perf_counter
from resource import getrusage,RUSAGE_SELF
from pathlib import Path
import json

def test():
    data=json.loads(Path('checkpoints/sample-119-0-2.json').read_text())
    n,w=data['n'],data['word']
    for m,y,d in [(640,3709,2),(512,3517,4),(448,3433,8),(1280,1657,8),(640,3929,2)]:
        ps=list(primes(20000))[:m]
        qs=dict(split(y))
        a=direct(ps,119,d,False)
        V=direct(qs,119,d,True)
        U=lambda q:max(a(q),2*a((q+1)//2))
        assert clears(margin(n,4096,4096,U,V,ps[-1]))
        for s in ([12,10,6,1] if y==3929 else [12]):
            start=perf_counter()
            v,c=verify(n,w,ps[-1],y,s,d,True,True)
            elapsed=perf_counter()-start
            assert (v=='素数')==clears(margin(n,4096,2**s,U,V,ps[-1]))
            print(v,m,ps[-1],y,d,s,round(elapsed,6),getrusage(RUSAGE_SELF).ru_maxrss,dict(c),flush=True)
    # 独立接口未决不能当作排除。
    assert combined(n,w,4751,3929,2,8)==('素数',0)
    assert combined(n,w,2000,2000,2,2)[0]=='未决'
    print('联合门',combined(n,w,2000,2000,2,2))
if __name__=='__main__':test()
