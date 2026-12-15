"""公开根、两种起点和连续截点的整数复验。仅在数据盘保存字段。"""
from pathlib import Path
from plus_check import data,shape,fold,small_div,wire,roots


def points(m):
    h,n = data(m)
    t = 1<<m
    a = [h**3-2*h,-h*h-1,-h**3-h,1-2*h*h,h-2*h**3,2-h*h]
    z = t*a[0]%n
    assert z==(27<<(7*m))-(6<<(3*m)) and z*z%n==h
    assert all(t*v%n==pow(z,2*j+1,n) for j,v in enumerate(a))
    assert pow(z,12,n)==n-1 and pow(z,8,n)!=1
    p,s = (9<<(5*m))+t,(54<<(7*m))-(3<<(3*m))
    assert (p*p-h**3)%n==(s*s+h**3)%n==0
    full = {b*t*v%n for v in a for b in (-1,1)}
    short = {p,s,n-p,n-s}
    assert len(full)==12 and len(short)==4 and short=={pow(x,3,n) for x in full}
    assert {x*x%n for x in full}==roots(h,n)
    return full,short


def check(n,c,j,wide=False):
    m = shape(n)
    if not m or len(c)!=n.bit_length() or set(c)-{"0","1"}:
        return False
    if not 0<=j<=2*m or (wide and j!=2*m):
        return False
    x = int(c[::-1],2)
    if x>=n:
        return False
    if m==1:
        return j==2 and x in roots(12,n)
    return pow(x,1<<(4*m-3-j),n) in points(m)[not wide]


def gaussian(a,b):
    p,q,r = a[0]*b[0],a[1]*b[1],sum(a)*sum(b)
    return p-q,r-p-q


def blocks(x,h,n):
    x0 = x
    parts = []
    for _ in range(4):
        x,v = divmod(x,h)
        parts.append(v)
    a,b,c,d = parts
    assert x==0
    A,B = a+c,d
    C,D = b,c
    u,v = gaussian((A-D,B+C),(A+D,B-C))
    y,z = gaussian((C,D),(2*A-D,2*B+C))
    assert (u-z+h*y+h*h*z+h**3*v)%n==x0*x0%n
    values = []
    for j in [0,1,-1,2,-2,3]:
        values.append(sum(t*j**i for i,t in enumerate(parts))**2)
    high = d*d
    assert all(values[k]==sum(parts[i]*parts[l]*j**(i+l)
               for i in range(4) for l in range(4)) for k,j in enumerate([0,1,-1,2,-2,3]))
    assert high==parts[3]**2


def cost(m,p,v,extra):
    return 4*(48*m+1)*(16+(p+v)*(m+6))+2*(8*m+7)+3+extra


def sample(m):
    h,n = data(m)
    full,short = points(m)
    seq = []
    for k in (3,9):
        v = 5**(9*k)%n
        for i in range(4*m):
            if i in (0,m,3*m):
                blocks(v,h,n)
            v = fold(v,v,m)
        v = small_div(v,5**k,n)
        assert v==pow(5,k*(h*h-1),n)
        steps = [v]
        for i in range(4*m-2):
            steps.append(fold(steps[-1],steps[-1],m))
        seq.append(steps)
    x,y = seq
    assert y[2*m]==pow(x[2*m],3,n)
    assert x[-1] in roots(h,n) and y[-1] in {h**3,n-h**3}
    assert pow(5,n//2,n)==n-1
    for i,v in enumerate((x[2*m],y[2*m],y[0])):
        if m==1 and i:
            continue
        c = wire(v,n)
        k = 2*m if i!=2 else 0
        assert check(n,c,k,i==0)
        for bad in [c+"0",c[:-1],"!",wire(0,n),wire(n,n),wire(1,n),wire(n-1,n)]:
            assert not check(n,bad,k,i==0)
        # 取负仍可能合法，不能用它充当必拒对照。
        assert check(n,wire(n-v,n),k,i==0)
        Path(f"checkpoints/field-{m}-{i}").write_text(c)
    if m>=2:
        assert x[-2] in full and y[-2] in short
        assert all(y[j]==pow(y[0],1<<j,n) for j in range(2*m+1))
        assert all(pow(y[j],1<<(4*m-3-j),n)==y[-2] for j in (0,m,2*m))
    print("合格",m,n.bit_length())
    if m in (26,417):
        for j in [0,2*m]:
            for cut in [2,3]:
                p,v = 4*m+j,4*m-cut-j
                print("步界",j,cut,p,p+v,v,cost(m,p,0,0),cost(m,p,v,0),cost(m,0,v,1))


def regression():
    for m in range(1,100):
        h,n = data(m)
        full,short = points(m)
        assert not check(n+2,wire(h,n),2*m)
        assert not check(n,wire(h,n),-1)
        if m>=2:
            for x in range(-12,14):
                v = pow(x,1<<(2*m-3),n)
                assert (v in full)==(pow(v,3,n) in short)
    for p,d,js in [(73,9,[0,6]),(409,102,[3,37,54,88]),(457,38,[5,24]),(1033,129,[19,105])]:
        assert all(p%t for t in range(2,p) if t*t<=p)
        assert pow(4,d,p)==1 and (p-1)%16==8
        assert [j for j in range(d) if not data(j)[1]%p]==js
    assert data(267)[1]%73**2==0
    for m in [3,5,6,9,267]:
        h,n = data(m)
        for x in [0,1,-1,h,n//73,*points(m)[0]]:
            for flag in [False,True]:
                assert not check(n,wire(x%n,n),2*m,flag)
    h,n = data(2)
    full,short = points(2)
    for x in range(n):
        v = x*x%n
        assert (v in full)==(pow(v,3,n) in short)==(v*v%n in roots(h,n))
    print("回归通过",n)


if __name__=="__main__":
    for m in (1,2,4,10,12,13,26,417):
        sample(m)
    regression()
