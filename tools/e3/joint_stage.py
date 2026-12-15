"""奇指数碰撞。大步余式树仅用首一除法，所有多项式系数在当前环内约简。"""
from joint import *

def smooth(b):
    from math import lcm
    d=1
    for i in range(3,b+1,2):d=lcm(i,d)
    return d

def collide(y,U,M,c):
    h=isqrt(U-1)+1
    J=(U+2*h-1)//(2*h)
    Z=(2-y*y)%M
    def series(x,w,t,k):
        for _ in range(k):
            yield x
            x,w=w,(w*t-x)%M
            c['递推乘']+=1
    a=list(series(Z,(Z**3-3*Z)%M,(Z*Z-2)%M,h))
    b=trace(Z,2*h,M,c)
    points=list(series(2,b,b,J+1))
    def reduce(P):return fmpz_poly([int(v)%M for v in P.coeffs()])
    def build(xs):
        if len(xs)==1:return fmpz_poly([-xs[0],1]),None,None
        i=len(xs)//2
        L,R=build(xs[:i]),build(xs[i:])
        c['多项式乘']+=1
        return reduce(L[0]*R[0]),L,R
    def ev(P,t):
        Q,L,R=t
        assert Q.leading_coefficient()==1
        c['首一余式']+=1
        H=reduce(P%Q)
        if L is None:return [int(H[0])]
        return ev(H,L)+ev(H,R)
    vals=ev(build(a)[0],build(points))
    G=gcd(prod(vals)%M,M)
    c['批次']+=1
    return G,a,points,vals

def split(M,g,blocks,c):
    s=gcd(pow(g,M.bit_length(),M),M)
    out=[]
    for m in blocks:
        v=gcd(s,m)
        if v>1:out.append(v)
        if v<m:out.append(m//v)
        c['分块']+=1
    return sorted(out)

def refine(M,blocks,a,points,vals,c):
    # 只在需批内定位时走此路径。完整支持相同也允许留待下个位置。
    for point,v in zip(points,vals):
        if gcd(v,M)==1:continue
        blocks=split(M,v,blocks,c)
        for t in a:blocks=split(M,point-t,blocks,c)
    return blocks

def probe(M,P,d,z,U,c,levels=None):
    y=trace(z,P*d//4,M,c)
    for _ in range(M.bit_length() if levels is None else levels):
        if U==1:G=gcd(y,M)
        else:G=collide(y,U,M,c)[0]
        yield G
        y=(y*y-2)%M
        c['平方']+=1

def certify(p):
    # 仅用于有足够完整二部的样本。筛素不能单独作为结论。
    P,M,_=shape(p)
    return p<(P-1)**2 and any(not dick(t,P*M//4,p) for t in range(80))

def pure(x):
    for k in range(1,x.bit_length()+1):
        a=int(fmpz(x).root(k))
        if a<=5:break
        if a**k==x and certify(a):return a
    return None

if __name__=='__main__':
    for M in [9,15,25,49,77,121,143,169,221]:
        for U in [1,2,3,8,17,37]:
            for y in range(M):
                g,a,b,v=collide(y,U,M,Counter())
                assert v==[prod(t-x for x in a)%M for t in b]
                h=len(a)
                t=2*h*len(b)-1
                G=prod(dick(y,i,M) for i in range(1,t+1,2))
                assert split(M,g,[M],Counter())==split(M,G,[M],Counter())
                assert gcd(pow(g,M.bit_length(),M),M)==gcd(pow(G,M.bit_length(),M),M)
    for y in range(77):
        g,a,b,v=collide(y,25,77,Counter())
        if g==77 and len(refine(77,[77],a,b,v,Counter()))>1:
            print('全环后分裂',77,y);break
    else:raise ArithmeticError
    print('通过')
