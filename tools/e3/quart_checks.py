"""精确整数回归。小帧逐列模拟，大帧只代入已证明或另行注明的费用公式。"""
from itertools import combinations
from math import gcd, prod, comb
from fractions import Fraction
from random import Random


def cut():
    rng = Random(2901)
    hits = 0
    for l in (2*3*5*7*11*13*17, 2**7*3**4*5**2*7*11):
        ds = sorted({d for i in range(1, int(l**.5)+2) if l%i == 0 for d in (i,l//i)})
        for _ in range(240):
            s = rng.sample(ds, rng.randrange(2, 12))
            m = len(s)
            mass = prod(a*b//gcd(a,b)**2 for a,b in combinations(s,2))
            assert l**(m*m//4)%mass == 0
        for q in range(1, 48):
            if gcd(q,l)>1:
                continue
            for c in (1,2,3,7):
                cells = {}
                for d in ds:
                    j = d.bit_length()-1
                    cells.setdefault((j,c*d//(1<<j),d%q),[]).append(d)
                for s in cells.values():
                    m = len(s)
                    if m>1:
                        assert (c*(c+1)*q*q)**comb(m,2)<l**(m*m//4)
                        hits += 1
    print("分组", hits)
    for q in (1,10,1000,10**6):
        a,b = q+1,2*q+1
        assert gcd(a,b)==gcd(a*b,q)==1 and b<2*a and (b-a)%q==0
        assert a*b==2*q*q+3*q+1


def factors(n):
    ps = {}
    r = 2
    while r*r<=n:
        while n%r==0:
            ps[r] = ps.get(r,0)+1
            n //= r
        r += 1
    if n>1:
        ps[n] = 1
    return ps


def ord_tests():
    for r,a in [(3,1),(3,2),(3,3),(5,1),(5,2),(7,1),(7,2)]:
        q = r**a
        count = 0
        for n in range(1+q,501,q):
            for x in range(n):
                check = sum(pow(x,i*(q//r),n) for i in range(r))%n==0
                exact = pow(x,q,n)==1 and gcd(pow(x,q//r,n)-1,n)==1
                assert check==exact
                if check:
                    count += 1
                    for p in factors(n):
                        assert (p-1)%q==0 and pow(x,q//r,p)!=1 and pow(x,q,p)==1
        assert count
        print("阶",q,"通过字段",count)
    n = 4525783922251
    assert n==4651*23251*41851 and (n-1)%9==0 and 4650%9!=0
    assert all(len(factors(p))==1 and factors(p)[p]==1 for p in (4651,23251,41851))
    assert pow(4102738696812,930,n)==1
    assert all(gcd(pow(4102738696812,930//p,n)-1,n)==1 for p in (2,3,5,31))
    assert pow(276,6,385)==1
    bad = prod(pow(276,6//p,385)-1 for p in (2,3))%385
    assert bad==110 and gcd(bad,385)==55
    print("旧例",factors(n-1), "非零误用",bad)
    for g in (6,30,60,630):
        ps = set(factors(g))
        ds = [d for d in range(1,21) if gcd(g,d)==1]
        for s in combinations(ds,3):
            n = prod(1+g*d for d in s)
            t = n-1
            for p in ps:
                while t%p==0:
                    t //= p
            packet = (n-1)//t
            assert all((g*d)%packet==0 for d in s)==(gcd(sum(s),g)==1)
    # 两个非互素坐标的反例与三坐标相加的穷举核对
    assert [(k%3,k%3) for k in range(3) if k%3==0]==[(0,0)]
    mods=(3,5,7)
    from collections import Counter
    dist=Counter(tuple((a+b*i)%r for i,r in enumerate(mods)) for a in range(prod(mods)) for b in range(8))
    assert len(dist)==105 and set(dist.values())=={8}
    mu=Fraction(57,50)
    assert 1-mu+mu**2/2-mu**3/6>Fraction(1,4)


def gate(n,k,x,e,q,square):
    # 九个数位轨为 n,E,X,A,B,C,D,源副本,累加器，另有一个移位标志。
    # 每一往返都读写整帧。有限控制中的操作只接触单列和有界进位。
    b=n.bit_length()
    m=(b+k+1)//k
    base=1<<k
    mask=base-1
    rad=base**m
    assert n%18==1 and n>1 and k>=3 and 0<=x<1<<b and 0<=e<1<<b and 0<=q<8*base
    width=(9*k+2)*m+1
    used=k+3+3*b+1+3*width+1
    cols=[]
    for i in range(m):
        cols.append([(v>>(k*i))&mask for v in (n,e,x,0,0,0,0,0,0)]+[0])

    def val(a):
        return sum(c[a]<<(k*i) for i,c in enumerate(cols))

    def check(a,factor,cc,lim,target):
        nonlocal used
        used+=4*width
        # 低位逐列比较 a+factor*E 与 j*n+target*R。初检用 j=-q。
        debt={j:0 for j in range(cc,lim+1)}
        for col in cols:
            sums={j:v+(0 if a is None else col[a])+factor*col[1]-j*col[0] for j,v in debt.items()}
            debt={j:v//base for j,v in sums.items() if v%base==0}
        return any(v==target for v in debt.values())

    if not check(None,1,-q,-q,1):
        return False,used+1

    def mul(a,b,dst):
        nonlocal used
        # 首趟装入移位副本，随后每趟把低位乘数消掉，回程在累加器顶部保留最后的进位。
        used+=4*width
        av,bv=val(a),val(b)
        for i,col in enumerate(cols):
            col[7],col[8],col[9]=col[a],0,int(i==0)
        rounds=0
        while True:
            used+=4*width
            digit=cols[0][7]
            adj=(-(cols[0][8]+digit*cols[0][b])*pow(cols[0][0],-1,base))%base
            carry=mark=0
            for col in cols:
                t=col[8]+digit*col[b]+adj*col[0]+carry
                col[8],carry=t&mask,t>>k
                col[9],mark=mark,col[9]
            assert cols[0][8]==0 and 0<=carry<base
            v,w=0,carry
            for col in reversed(cols):
                col[7],v=v,col[7]
                col[8],w=w,col[8]
                if mark:
                    col[dst]=col[8]
            rounds+=1
            assert val(8)<3*n
            if mark:
                break
        assert val(dst)<2*n and rounds==m and (rad*val(dst)-av*bv)%n==0

    def add(a,b,dst,minus=False):
        nonlocal used
        used+=8*width
        expect=val(a)+(-1 if minus else 1)*val(b)
        carry=debt=0
        for col in cols:
            u=col[a]+(2*col[0]-col[b] if minus else col[b])+carry
            col[8],carry=u&mask,u>>k
            debt=(col[8]-2*col[0]+debt)//base
        assert carry==0
        carry=0
        for col in cols:
            u=col[8]-(2*col[0] if debt==0 else 0)+carry
            col[dst],carry=u&mask,u>>k
        assert carry==0 and val(dst)==expect%(2*n)

    mul(2,2,3)
    if square:
        add(3,2,4)
        add(3,2,5,True)
        mul(4,4,4)
        mul(5,5,5)
        add(4,5,6,True)
        add(6,1,6)
        add(6,1,6)
        mul(6,6,6)
        good=check(6,12,0,25,0)
    else:
        mul(3,2,4)
        mul(4,4,5)
        add(4,5,6)
        good=check(6,1,0,3,0)
    return good,used+1


def price(b,k,pure):
    m=(b+k+1)//k
    w=(9*k+2)*m+1
    trips=(4*m+16) if pure else (3*m+7)
    return k+3+3*b+1+3*w+1+4*w*trips+1


def scan_field(n, k, cert):
    # 仿真编译器的证书截断、列填充和反转，计入空读、尾检及停机。
    b=n.bit_length()
    r=iter(cert)
    ticks=0
    right=[]
    left=[]
    col=[]
    def push():
        col.extend([(0,0)]*(k-len(col)))
        right.extend([1]+[a[j] for j in (0,1) for a in col]+[0]*(k+1))
        col.clear()
    for i in range(b):
        ticks+=2
        bit=next(r,None)
        if bit is None:
            return False,ticks+len(right)+1
        col.append((bit,(n>>i)&1))
        if len(col)==k:
            push()
    ticks+=1
    assert n%6==1
    pad=len(col)==k-1
    push()
    if pad:
        push()
    right.append(0)
    ticks+=3*len(right)+1
    while right:
        left.append(right.pop())
    m=(b+k+1)//k
    assert len(left)==(3*k+2)*m+1
    x=z=0
    for i in range(m):
        assert left.pop()==1
        x+=sum(left.pop()<<(k*i+j) for j in range(k))
        z+=sum(left.pop()<<(k*i+j) for j in range(k))
        for _ in range(k+1):
            assert left.pop()==0
    assert left==[0] and z==n
    rad=1<<(m*k)
    t=x*x
    y=(t+(-t*pow(n,-1,rad)%rad)*n)//rad
    assert y<2*n
    ticks+=(m+1)*((12*k+8)*m+4)+2
    return (y+3)%n==0 and next(r,None) is None,ticks


def verify_field():
    for k in (4,6,8):
        for n in (7,13,19,25,55,85,115,247,451,1003):
            b=n.bit_length()
            m=(b+k+1)//k
            total=2*b+3*(3*k+2)*m+7+(m+1)*((12*k+8)*m+4)
            allowed=False
            for x in range(1<<b):
                pre=[x>>j&1 for j in range(b)]
                ok,t=scan_field(n,k,pre)
                assert t==total and ok==((x*x+3*(1<<(m*k)))%n==0)
                allowed|=ok
                assert scan_field(n,k,pre+[1]*13)==(False,total)
            assert allowed==all((p-1)%3==0 for p in factors(n))
            for j in range(b):
                ok,t=scan_field(n,k,[0]*j)
                assert not ok and t<total
    print("三阶全字段、截断与尾串核对通过")


def family():
    # 有限边界只核对共同乘数及加法约束，不据此断言通过全部旧门。
    for g in range(6,100000,6):
        if g%9==0:
            continue
        for v in range(7,56,6):
            for u in range(v+6,100,6):
                l=v*u//gcd(v,u)
                if gcd(l,g)>1 or (1+u+v)%3:
                    continue
                ps=[1+g*d for d in (1,v,u)]
                if (prod(ps)-1)%(g*l) or any(factors(p)!={p:1} for p in ps):
                    continue
                assert (prod(ps)-1)%9==0 and all((p-1)%9 for p in ps)
                print("九阶失败子族",prod(ps),ps,g,l,[1,v,u])
                return
    raise AssertionError("样例缺失")


def main():
    verify_field()
    family()
    cut()
    ord_tests()
    rng=Random(17)
    cnt=pos=0
    for n in list(range(19,260,18))+[4525783922251,19**2,19**3]:
        b=n.bit_length()
        for k in (3,4,7,16):
            rad=1<<(k*((b+k+1)//k))
            q,e=divmod(rad,n)
            for x in list(range(min(1<<b,85)))+[rng.randrange(1<<b) for _ in range(25)]:
                u=x*pow(rad,-1,n)%n
                ok=(pow(u,6,n)+pow(u,3,n)+1)%n==0
                for pure in (False,True):
                    got,bill=gate(n,k,x,e,q,pure)
                    assert got==ok and bill==price(b,k,pure)
                    assert not gate(n,k,x,e^1,q,pure)[0]
                    cnt+=1
                    pos+=int(got)
    assert pos
    print("九阶逐列",cnt,pos)
    for b in (131072,149197,10**9):
        k=16384
        m=(b+k+1)//k
        d=2*b+3*(3*k+2)*m+7
        print("位长、三阶、二幂、九阶普通、九阶纯平方",b,d+(m+1)*(196616*m+4),d+362*(m*(196616*m+4)+2),price(b,k,False),price(b,k,True))


if __name__=="__main__":
    main()
