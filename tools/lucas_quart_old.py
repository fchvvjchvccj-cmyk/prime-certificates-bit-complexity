"""沿用旧帧，同一份图分别计入三通道和六通道。"""
from lucas_radix_fold import WINDOWS,execute,params,Split,parallel

for k,u in WINDOWS+[(532,False)]:
    n=params(k,u)[0]
    for label in ("A","I","J"):
        data,g,key=execute(k,u,label)
        _,v,_=execute(k,u,label,data or (0,))
        def run(graph):
            a=Split(k,u,"F",k==15).replay(graph)
            three=a[2]-(a[0]-sum(graph.bill()[:2]))*(k+20)
            six=parallel(graph,a,k)
            return sum(graph.bill()[:2]),a[0],max(graph.depth),graph.stats()[6],six[0],three,six[3]
        print(n.bit_length(),label,key,run(g),run(v),flush=True)
    if k==15:
        def f(x):
            return x**7-7*x**5+14*x**3-7*x
        assert f(10809)<n<=f(10816)<2*n and (f(10816)%n-f(10809)%n)%7==1
