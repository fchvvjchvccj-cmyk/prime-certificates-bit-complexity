"""构造四个平衡分量的定向样例，并重算六个方向的所有确定性窗口。"""
from race_hex import *
import cubic_lattice as end

def lift(p,k,sign):
    x = next(r for r in range(p) if (r*r+sign*r+1)%p==0)
    for j in range(1,k):
        a = p**j
        x += a*((-(x*x+sign*x+1)//a)*pow(2*x+sign,-1,p)%p)
    return x

def fixture():
    m = 5**7*11**5*7**12*13**9
    x = sum(r*(m//v)*pow(m//v,-1,v) for r,v in (
        (1,5**7),(-1,11**5),(lift(7,12,1),7**12),(lift(13,9,-1),13**9)))%m
    n = x+(((1<<299)-x+m-1)//m)*m
    while n<1<<300:
        if gcd(n,6)==1 and all(pow(z,n-1,n)==1 for z in (2,3,5)):
            return n
        n += m
    raise ValueError("样例搜索失败")

def detect(n):
    # 仅从输入抽取四个公开素数的主幂。此处构造的是特制样例。
    parts = []
    for v,r,bits in zip(phi(n),(5,11,7,13),(15,17,33,33)):
        a = 1
        while v%(a*r)==0 and a.bit_length()<=bits:
            a *= r
        parts.append(a)
    return tuple(parts)

def windows(n,f):
    assert gcd(n,f)==1 and n.bit_length()==300 and f**10>=n**3
    scans = roots = moves = 0
    divs = set()
    for a in sorted({pow(n,i,f) for i in range(6)}):
        data = end.basis(n,f,a,3)
        for j in range(30):
            r,_,stat = end.one(n,f,a,3,1<<(10*j+10),1<<(300-10*j),data)
            scans += 1
            roots += len(r)
            moves += stat[0]
            for x in r:
                if 1<x<n and x%f==a and n%x==0 and 1<<(10*j)<=x<1<<(10*j+10):
                    divs.add(x)
        print("checked",scans,roots,moves,len(divs),flush=True)
    return divs

def run():
    n = fixture()
    parts = detect(n)
    M = prod(parts)
    print("input",n,"parts",parts,"M",M,M.bit_length())
    L,drops = prepare(n,parts)
    B = Lattice(n,tuple(v//a for v,a in zip(phi(n),parts)))
    def height(rows):
        return max(abs(x).bit_length() for v in rows for x in v)
    print("heights gen,check,drop,basis",*(height(z) for z in
        (B.projection(),L.tests,drops,L.basis)))
    for t in range(1000):
        j = direction(n,t)
        if j not in (1,5):
            continue
        A = Algebra(n,t)
        A.steps.clear()
        Y = generate(A,j,parts)
        gen = A.steps.copy()
        A.steps.clear()
        ok = verify(A,j,Y,(L,drops))
        print("try",t,j,ok,len(Y),dict(gen),dict(A.steps))
        if ok:
            break
    else:
        raise ValueError("没有命中")
    assert len(Y)==2
    # 重放一份来自同一参数的完整算术判据，无需信任格矩阵或输入素性。
    assert direction(n,t)==j
    assert verify(Algebra(n,t),j,Y,prepare(n,detect(n)))
    for y in Y:
        assert A.power(y,n)==A.sig(y,j) and A.power(y,M)==ONE
    assert all(any(A.power(y,M//l)!=ONE for y in Y) for l in factors(M))
    print("arithmetic OK",flush=True)
    assert not windows(n,M)
    print("prime via six directions",n)

if __name__=="__main__":
    run()
