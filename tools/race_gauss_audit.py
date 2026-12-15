"""第 25 轮独立审计。补充方向、赋值秩、恶意三坐标与精确费用。"""
from race_gauss import *
from fractions import Fraction
from itertools import product

NORM = {2:(1,1),29:(1,2),43:(6,1),71:(8,1)}

def valuation(l):
    # 求固定嵌入的七次单位根在 l 的十一次方上的提升。
    t = next(i for i in range(2,l) if pow(i,7,l)==1)
    for j in range(1,11):
        t = next(t+r*l**j for r in range(l) if pow(t+r*l**j,7,l**(j+1))==1)
    v = []
    for h in (1,2,4):
        x = sum(c*t**(h*i) for i,c in enumerate(U[l]))
        d = 0
        while x%l==0:
            d += 1
            x //= l
        v.append(d-5)
    a,b,c = v
    det = a**3+b**3+c**3-3*a*b*c
    assert det and max(v)<=5
    print("rank",l,t,v,det)

def alpha(j,p):
    a,b = NORM[j]
    delta = add(add(z(1),z(2)),z(4))
    delta = add(ONE,scale(2,delta))
    assert mul(delta,delta)==scale(-7,ONE)
    num = add(scale(a,ONE),scale(b,delta))
    return get(mul(num,num),a*a+7*b*b,p)

def enhanced(p):
    a,b,m = shape(p)
    e = (p+1)//14
    i = next((i for i in AUX if chi(i,p)),None)
    j = next((j for j in AUX if leg(j,p)==-1),None)
    if not i and b!=7 or not j and a>4:
        return False
    if b==7:
        v = z(pow(e,-1,7))
        c = 1
    else:
        v = get(U[i],i**5,p)
        c = chi(i,p)
    w = scale(-1,ONE) if a==2 else alpha(2 if a==4 else j,p)
    assert power(w,(p+1)//2,p)==red(scale(-1,ONE),p)
    u = mul(mul(v,v,p),power(w,7,p),p)
    assert power(u,e,p)==red(scale(-1,z(2*c)),p)
    if b==7 and a>2:
        # 二次子域的迹仅需第一坐标。
        t = red(trace(w),p)
        assert t[1:]==(0,0) and pair(t,(p+1)//4,p)[0]==(0,0,0)
    return True

def malicious(n):
    a,b,_ = shape(n)
    target = red(scale(-1,trace(z(1))),n)
    # 目标已归一化。一次 C2 的情形直接核验所有坐标。
    hits = 0
    for y in product(range(n),repeat=3):
        if short(y,a,b,n)==target:
            hits += 1
    assert not hits or possible(n)
    print("adversarial",n,n**3,hits,finish(n))

def literal(e):
    if e==1:
        return 0,0
    if not e%2:
        r,m = literal(e//2)
        return r+1,m
    # 初始 (C1,C2)，最后一位只算所需的那一支。
    r = e.bit_length()-1
    return r+1-(e%2),r-1+e%2

def price(n):
    a,b,m = shape(n)
    s,k = a.bit_length()-1,1
    while b>7:
        b //= 7
        k += 1
    S,M = literal(m)
    u,v = s+k-2,3*(k-1)
    p,r = literal((n+1)//14)
    print("graph",n,"project",S,M,4*S+6*M,"tail",u,v,4*u+6*v,"direct",p,r,4*p+6*r)
    # 旧原始域上二次代数的直接程序，二元组按三乘积乘、二乘积平方。
    if n%24==7 and s>=3:
        print("old",n,1+2*(m.bit_length()-1)+3*(m.bit_count()-1),6+2*((n+1)//(14*m)).bit_length()-2+3*(((n+1)//(14*m)).bit_count()-1))

def masks(n,i,j):
    a,b,m = shape(n)
    # u(x) 的可能值由 x 的模 14L 类决定。此处只作小规模独立交叉验算。
    l = a*b
    out = set()
    for x in range(1,14*l,a):
        if (x**3-1)%l:
            continue
        u = (x**3-1)//l
        p = (2*chi(i,n)*u*pow(m,-1,7))%7
        # x 模 4 已定，故二次符号的互反因子已定。
        for r in range(1,i):
            if chi(i,r)!=p:
                continue
            for t in ([r] if j==i else range(1,j)):
                if (LOG[j][t]+(j//2)*(x//2)-u)%2:
                    continue
                out.add(((n*pow(x,-1,14*l)-x)%(14*l),
                         (n*pow(r,-1,i)-r)%i,(n*pow(t,-1,j)-t)%j))
    return out

def check(limit):
    for l in AUX:
        valuation(l)
        assert all(gcd(TAB[i,j][1],l)>1 for i,j in TAB if l in (i,j))
        try:
            get(U[l],l**5,l*l)
        except AssertionError:
            pass
        else:
            raise ValueError("退化分母未拒绝")
    stats = Counter()
    first = {}
    for p in range(13,limit+1,14):
        if not prime(p):
            continue
        old,extended = bool(select(p)),enhanced(p)
        assert not old or extended
        stats[old,extended] += 1
        first.setdefault((old,extended),p)
    print("extension",limit,stats,first)
    for n in (13,27,41,55,83):
        malicious(n)
    for n in (3583,1567,139,97,27,125,1651,13201):
        price(n)
    assert verify(27,29,29)[:2]==(True,True) and finish(27)[0]
    # 删除误用的特征假设。d=1 时负目标本身就是伪造证书。
    for i,j in ((29,29),(71,71)):
        allowed = masks(27,i,j)
        assert ((3-9)%392,(3-9)%i,(3-9)%j) in allowed
    for n in (125,13201):
        i,j = select(n)[0]
        y = red(scale(-1,trace(z(2*chi(i,n)))),n)
        assert short(y,*shape(n)[:2],n)==y and not verify(n,i,j)[0]
        allowed = masks(n,i,j)
        print("forgery",n,i,j,y,finish(n),[d for _,d in candidates(n)
              if (d%196,d%i,d%j) in allowed])
    for b in (131072,2097152):
        N = (b+16385)//16384
        W = 147459*N+1
        print("cap",b,N,W,288*N,(2*b*b-5*(b+W+25)-1)//(20*W),
              "literal",b-5,4*W*(b-5),"full",4*W*288*N)
    print("density",Fraction(171,196),Fraction(2400,2401)*Fraction(31,32))

if __name__=='__main__':
    check(15000)
