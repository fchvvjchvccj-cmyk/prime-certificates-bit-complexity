"""四坐标逐轮扫描、边界进位、固定插值及同输入排程计费。"""
from math import prod
from plus_check import data, small_div, wire
from ray_check import points
from pathlib import Path


def expand(x,h):
    out = []
    for i in range(4):
        x,y = divmod(x,h)
        out.append(y)
    assert not x
    return out


def interpolation(x,h,n):
    a = expand(x,h)
    pts = (0,1,-1,2,-2,3)
    c = [0]*6+[120*a[-1]**2]
    for j in pts:
        v = sum(t*j**i for i,t in enumerate(a))
        assert abs(v)<40*h
        y = (v*v-a[-1]**2*j**6)
        p = [1]
        for k in pts:
            if k!=j:
                p = [t-k*u for t,u in zip([0]+p,p+[0])]
        scale = prod(j-k for k in pts if k!=j)
        assert 120%scale==0
        for i,t in enumerate(p):
            c[i] += t*y*(120//scale)
    assert all(t%120==0 for t in c)
    assert sum(t//120*h**i for i,t in enumerate(c))==x*x
    assert (c[0]-c[4]-c[6]+(c[1]-c[5])*h+(c[2]+c[4])*h**2+
            (c[3]+c[5])*h**3)//120%n==x*x%n


def scan(x,h,n,L):
    a,b,c,d = expand(x,h)
    p = q = r = s = 0
    for j in range(L,-1,-1):
        i = 4*j
        u,v,w,z = (a>>i)&15,(b>>i)&15,(c>>i)&15,(d>>i)&15
        f = b*z+c*w+d*v
        g = c*z+d*w
        P = 16*p+a*u-f-d*z
        Q = 16*q+a*v+b*u-g
        R = 16*r+a*w+b*v+c*u+f
        S = 16*s+a*z+b*w+c*v+d*u+g
        t,p = divmod(P,h)
        l,q = divmod(Q,h)
        m,r = divmod(R,h)
        k,s = divmod(S,h)
        assert max(abs(t),abs(l),abs(m),abs(k))<=128
        p,q,r,s = p-k,q+t,r+l+k,s+m
        assert max(abs(p),abs(q),abs(r),abs(s))<2*h
    e,y = divmod(p+h*(q+h*(r+h*s)),n)
    assert abs(e)<=3 and y==x*x%n
    return y


def price(m,cnt,external):
    L = m//2
    return 4*(80*L+1)*(64+cnt*(L+10))+2*(8*m+7)+3+external


def run(m):
    h,n = data(m)
    L = m//2
    assert h==(3*4**(m%2))<<4*L
    for x in [0,1,n-1,h-1,h,h**3-1,n//2]:
        interpolation(x,h,n)
        scan(x,h,n,L)
    x = 5**81%n
    for j in range(4*m):
        x = scan(x,h,n,L)
    y = small_div(x,5**9,n)
    for j in range(4*m-3):
        if j in (0,2*m):
            assert Path(f"checkpoints/field-{m}-{2 if not j else 1}").read_text()==wire(y,n)
        y = scan(y,h,n,L)
    assert y in points(m)[1]
    print(m,price(m,4*m,0),price(m,6*m,0),price(m,8*m-3,0),
          price(m,4*m-3,1),price(m,2*m-3,1))


if __name__=="__main__":
    for m in (10,12,13,26,417):
        run(m)
