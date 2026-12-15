"""在有理数多项式环中计算无穷远展开。系数按升幂排列。"""
from fractions import Fraction as F

def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b)))])

def mul(a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return trim(c)

def scale(a,c):
    return trim([x*c for x in a])

def sub(a,b):
    return add(a,scale(b,-1))

def monic(a):
    return scale(a,F(1,a[-1])) if a else ()

def gcd(a,b):
    while b:
        b=monic(b)
        while len(a)>=len(b):
            a=sub(a,scale((0,)*(len(a)-len(b))+b,a[-1]))
        a,b=b,a
    return monic(a)

def series(k,n):
    # (1+a*u+u²)^(-1/k) 的系数，由对数导数递推。
    h=[(F(1),)]
    t=-F(1,k)
    for i in range(1,n+1):
        h.append(add(scale((0,)+h[-1],(t-i+1)/i),
                     scale(h[i-2],(2*t-i+2)/i) if i>=2 else ()))
    return h

def gap(k,m):
    h=series(k,m+5)
    return [sub(h[m+j],h[m-j]) for j in range(1,6)]

def jet(k,m):
    # 只使用前面三个负频率，允许误差在其余全部频率任意取值。
    d=gap(k,m)
    v=series(1,2)
    a,b=(sub(d[j],mul(d[0],v[j])) for j in (1,2))
    c=gcd(a,b)
    print("系数消元",k,m,len(a)-1,len(b)-1,c,flush=True)
    assert c==((16,0,-8,0,1) if k==2 else (1,))
    return a,b

def enumerate_degrees(n,budget):
    # 记录每个主元的首次插入次序及来源。相撞前各主元均来自创纪录的门。
    # 目标 27、81 及其二倍族，至多允许一次未刷新最大次数。
    steps=budget//2
    assert n>2**(steps-2)
    result=set()
    def walk(ds,history,money,slack):
        if n in ds:
            result.add(history)
            return
        M=max(ds)
        if M<<(money//2)<n:
            return
        for i in ds:
            for j in ds:
                if i<j:
                    continue
                for cost in ([2,3] if i==j else [3]):
                    if cost>money:
                        continue
                    v=i+j
                    if v<=M and slack:
                        continue
                    if v not in ds:
                        choices=(v,)
                    elif i==j and len([z for z in ds if z>i and z<v])==0:
                        # 若旧门也是等次双输入，减去同首项后得到 g_i 乘低次量，再加低次量的积。
                        prev=next(z for z in history if z[0]==v)
                        B=max([z for z in ds if z<i]+[0])
                        if prev[1:]==(i,i,2) and cost==2:
                            choices={i+l for l in ds if l<i}
                        elif prev[1:3]==(i,i):
                            choices=set(range(2,2*B+1))|{i+l for l in ds if l<i}
                        else:
                            choices=range(2,v)
                    else:
                        choices=range(2,v)
                    for t in choices:
                        if t in ds or max(M,t)<<((money-cost)//2)<n:
                            continue
                        walk(ds+(t,),history+((t,i,j,cost),),money-cost,slack or t<=M)
    walk((1,),(),budget,False)
    return result

def check():
    for n,b in [(27,13),(81,17)]:
        for a in range(5):
            results=enumerate_degrees(n<<a,b+2*a)
            print("主元",n<<a,len(results),flush=True)
            for row in sorted(results):
                assert n==81
                extra=[v for v in row if v[0]!=v[1]+v[2]]
                assert len(extra)==1
                t,i,j,c=extra[0]
                assert t%17==0
                s=t//17
                assert (i,j,c)==(16*s,16*s,2)
                assert [(x,y,z) for x,y,z,w in row if w==3]==[(81*s,64*s,17*s)]
                assert all(x==y*2==z*2 or x in (t,81*s) for x,y,z,_ in row)
            assert len(results)==(0 if n==27 else 2*(a+1))

def exceptional():
    # 十六单位下唯一可能需要四次修正项的情形。以十九为好素数排除有理根。
    h=series(6,10)
    u=scale(h[1],F(1,2))
    v=scale(sub(h[2],mul(u,u)),F(1,2))
    w=sub(scale(h[3],F(1,2)),mul(u,v))
    c=sub(scale(sub(h[4],mul(v,v)),F(1,2)),mul(u,w))
    beta=sub(h[5],scale(add(add(w,mul(u,c)),mul(v,w)),2))
    r=sub(h[9],h[7])
    p=add(add(sub(h[10],h[6]),(0,)+r),scale(mul(beta,beta),F(5,2)))
    assert gcd(p,beta)==(1,)
    # 二十四次主元先迫使 A=±2，再与八次主元的第一对系数比较。
    assert gcd(r,(-4,0,1))==(1,)
    # 十六次等次普通乘的两级近似。先清二重极点，再在 A=0 排除剩余读数。
    d=gap(3,16)
    f=add(add(d[2],scale((0,)+d[1],2)),add(d[0],(0,0)+d[0]))
    assert gcd(beta,f)==(0,1) and d[1][0]!=0 and not r[0]
    q=19
    a=[t.numerator*pow(t.denominator,-1,q)%q for t in p]
    assert a[-1] and all(sum(v*x**i for i,v in enumerate(a))%q for x in range(q))
    print("四十九次例外",beta,p,a)

if __name__=='__main__':
    for k,m in [(4,12),(6,8),(10,8),(2,24)]:
        jet(k,m)
    check()
    exceptional()
