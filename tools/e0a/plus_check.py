"""正方向八次位长族，固定底投影、独立验收和折叠乘法复验。"""
from math import gcd, isqrt
from pathlib import Path
from sys import argv


def data(m):
    h = 3 << (2*m)
    return h,h**4-h*h+1


def shape(n):
    m,r = divmod(n.bit_length()-7,8)
    return m if not r and m>=1 and data(m)[1]==n else None


def roots(h,n):
    return {sign*v % n for v in (h,h**3,h**3-h) for sign in (-1,1)}


def wire(x,n):
    return format(x,'0%db'%n.bit_length())[::-1]


def accept(n,c,mode):
    m = shape(n)
    if not m or mode not in ('quarter','half','euler'):
        return False
    if mode=='euler':
        return c=='1' and pow(5,(n-1)//2,n)==n-1
    if len(c)!=n.bit_length() or set(c)-{'0','1'}:
        return False
    x = int(c[::-1],2)
    if not 0<=x<n:
        return False
    if mode=='half':
        return pow(x,1<<(4*m-1),n)==n-1
    h = data(m)[0]
    return pow(x,1<<(2*m-2),n) in roots(h,n)


def small_div(x,c,n):
    j = (-x*pow(n,-1,c))%c
    y,r = divmod(x+j*n,c)
    assert not r and 0<=y<n
    return y


def fold(a,b,m):
    # 一轮按十六进制最高位向最低位读，低位算术可与后继的进位合并。
    z = 9 << (4*m)
    x,y = a%z,a//z
    c,d = b%z,b//z
    p = q = 0
    for j in range(m,-1,-1):
        u,v = c>>(4*j),d>>(4*j)
        if j<m:
            u,v = u&15,v&15
        P = 16*p+u*x-v*y
        Q = 16*q+u*y+v*(x+y)
        assert max(abs(P),abs(Q))<78*z
        i,r = divmod(P,z)
        l,t = divmod(Q,z)
        p,q = r-l,t+i+l
        assert max(abs(p),abs(q))<2*z
    n = z*z-z+1
    k,out = divmod(p+z*q,n)
    assert abs(k)<=3 and out==a*b%n
    return out


def chain(m,mode,slow):
    h,n = data(m)
    def run(x,t):
        if not slow:
            return pow(x,1<<t,n)
        for _ in range(t):
            x = fold(x,x,m)
        return x
    if mode=='quarter':
        x = small_div(run(5**27%n,4*m),125,n)
        y = run(x,2*m)
        assert y==pow(5,h**3-h,n)
        return wire(y,n),run(y,2*m-2) in roots(h,n)
    x = small_div(run(5**81%n,4*m),5**9,n)
    assert x==pow(5,9*(h*h-1),n)
    return ('1' if mode=='euler' else wire(x,n)),run(x,4*m-1)==n-1


def exception():
    # 对所有小参数比较直接方向搜索与逆向递推，不用概率筛。
    S = set()
    for d in range(2,32):
        x,y = 0,d
        while y<=3000:
            k = d*d-1
            x,y = y,k*y-x
            if y<=3000:
                n = y**4-y*y+1
                assert n==(1+x*y)*(1+(k*y-x)*y)
                S.add(y)
    R = set()
    smooth = []
    for h in range(2,3001):
        n = h**4-h*h+1
        if any(n%(1+i*h)==0 for i in range(1,h)):
            R.add(h)
            a = h
            for p in (2,3):
                while a%p==0:
                    a //= p
            if a==1:
                smooth.append(h)
    assert S==R and smooth==[6,16,24,288]
    print('classification',len(S),smooth)
    for h,a in [(6,2),(16,6),(24,3),(288,110)]:
        n = h**4-h*h+1
        f = 1+a*h
        assert n%f==0
        print('exception',h,f,n//f)
    assert (19**4-19**2+1)%169==0
    # 真正的伪造。两个素因子上均有十六阶单位。
    for h,pp in [(6,[13,97]),(16,[97,673])]:
        n = h**4-h*h+1
        x = 0
        for p in pp:
            v = next(i for i in range(2,p) if pow(i,h,p)==1 and
                     all(pow(i,h//t,p)!=1 for t in (2,3) if h%t==0))
            x += v*(n//p)*pow(n//p,-1,p)
        x %= n
        assert x!=1 and pow(x,h,n)==1 and gcd(n,x-1)==1
        print('forged',h,x)
    for h in [6,16,24,288,19]:
        n = h**4-h*h+1
        assert not accept(n,wire(h,n),'quarter')


def run(limit):
    exception()
    for m in range(1,limit+1):
        h,n = data(m)
        assert n.bit_length()==8*m+7 and n%5==3
        assert len(roots(h,n))==6 and all(pow(x,6,n)==n-1 for x in roots(h,n))
        c,ok = chain(m,'quarter',False)
        assert ok==accept(n,c,'quarter')
        assert ok==(pow(5,n//2,n)==n-1)
        if m<=2:
            assert all(accept(n,wire(i,n),'quarter')==(i in roots(h,n) if m==1 else pow(i,4,n) in roots(h,n))
                       for i in range(0,n,1 if m==1 else 239))
        if ok or m<=16:
            for mode in ['quarter','half','euler']:
                w,hit = chain(m,mode,m>=2)
                assert hit==ok==accept(n,w,mode)
                for bad in [w[:-1],w+'1',wire(n,n),wire(1,n),wire(n-1,n),wire(0,n),'']:
                    assert not accept(n,bad,mode)
                assert not accept(n+2,w,mode)
            if ok:
                file = Path('checkpoints')/('m%d'%m)
                file.write_text(c)
                assert accept(n,file.read_text(),'quarter')
                print('certified',m,n.bit_length())
        if m%50==0:
            print('through',m)


if __name__=='__main__':
    run(int(argv[1]))
