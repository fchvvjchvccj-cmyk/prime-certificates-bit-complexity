"""结果式独立核算。整数消元和模素数多项式求交不依赖符号库。"""
from math import comb, gcd, prod

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def det(a):
    z = sign = 1
    for j in range(len(a)-1):
        k = next((i for i in range(j,len(a)) if a[i][j]),None)
        if k is None:
            return 0
        if k != j:
            a[k],a[j] = a[j],a[k]
            sign *= -1
        q = a[j][j]
        for i in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                r = q*a[i][h]-a[j][h]*a[i][j]
                assert r%z==0
                a[i][h] = r//z
        z = q
    return sign*a[-1][-1]

def polys(d):
    assert d%2==0
    a = [1]+[0]*(d-1)+[1]
    if d%4==2:
        a = [(-1)**(j//2) if j%2==0 else 0 for j in range(d-1)]
    b = [2*comb(d,j) if j%2==0 else 0 for j in range(d+1)]
    return a,b

def resultant(a,b):
    m,n = len(a)-1,len(b)-1
    return det([[0]*i+a[::-1]+[0]*(n-i-1) for i in range(n)]
               +[[0]*i+b[::-1]+[0]*(m-i-1) for i in range(m)])

def intersect(a,b,p):
    a,b = trim([u%p for u in a]),trim([u%p for u in b])
    while b:
        inv = pow(b[-1],-1,p)
        while len(a)>=len(b):
            k = a[-1]*inv%p
            for i,v in enumerate(b[::-1]):
                a[-1-i]=(a[-1-i]-k*v)%p
            trim(a)
        a,b = b,a
    return len(a)-1

def powg(x,n,m):
    d = (x*x+4)%m
    def mul(u,v):
        a,b = u
        c,e = v
        return ((a*c-d*b*e)%m,(a*e+b*c+d*b*e)%m)
    a,b = (1,0),(0,1)
    while n:
        if n&1:
            a = mul(a,b)
        b = mul(b,b)
        n //= 2
    return a==(d,m-1)

def main():
    for d in (2,4,6,8,10,12,14,18,30):
        a,b = polys(d)
        R = resultant(a,b)
        assert 0<abs(R)<=2**(d*(d+1))
        print('结果式',d,abs(R))
    # 直接验完全因式分解，枚举可能的局部非分裂素数。
    fac = {2:28,3:46,5:46,11:8,19:8,29:28,61:16,181:8,241:8,269:4,421:8}
    assert prod(p**e for p,e in fac.items())==abs(R)
    assert all(all(p%j for j in range(2,p)) for p in fac)
    for p in fac:
        if (p+1)%30==0:
            xs = [x for x in range(1,p) if pow(x*x+4,p//2,p)==p-1
                  and powg(x,p+30*(p-1),p) and powg(4*pow(x,-1,p),p+30*(p-1),p)]
            print('局部允许',p,len(xs),xs)
            assert len(xs)=={29:14,269:2}[p]
    ps = [220529,6836369,46531409]
    n = prod(ps)
    for p in ps:
        assert (n-1)%(p-1)==0 and gcd(n+1,p+1)==30
        print('交集',p,R%p,intersect(a,b,p))
        assert R%p and intersect(a,b,p)==0
    # 同一个全局种子的两个参数直接在合数环上比较。
    for x in (68280241019266921617,67031039220598253850,39673195371024216156):
        y = 4*pow(x,-1,n)%n
        assert powg(x,n,n) and not powg(y,n,n)
        print('二次筛',x,y)
    for b in (31,32,33,64,128):
        print('误差',b,2*b*(4*2**((b-1)/2)+2)/(2**(b-1)-1))
    assert (144*32*5)**2<2**31

if __name__=='__main__':
    main()
