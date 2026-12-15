"""优化连续窗口的浮点探索，证明另用有理界。"""
from math import log,sqrt
def mix(c,w,y,z,s):
    pts=sorted(set([1,y,z]+[x for x in [1/w,2/w,3/w] if 1<x<z]))
    tot=-s*w
    for a,b in zip(pts,pts[1:]):
        u,v=min([(w,0),(0,1),(-w,4)] if a<y else [(w/2,0),(-w/2,2)],key=lambda p:p[0]*(a+b)+2*p[1])
        tot+=u*log(b/a)+v*(1/a-1/b)
    return tot
def opt(f,a,b):
    for _ in range(28):
        x=(2*a+b)/3
        u=(2*b+a)/3
        if f(x)>f(u):b=u
        else:a=x
    return f((a+b)/2)
for k in (2,3):
    def rate(y,z,verbose=False):
        a=0 if k==2 else log(2/sqrt(3))/2
        g=sum(opt(lambda w:mix(2,w,y,z,s),0,2) for s in (a,a+log(k)/2))
        return (g/4-(1-2/k)*(1-1/y)/2)/(2-1/y-1/z)
    print(k,1/(2*k),max((opt(lambda z:rate(y,z),max(y,1.01),9),y) for y in (1+i/100 for i in range(0,301,5))))
