"""按真实位宽分别记录两种辅助、主投影、自验、独验和固定帧乘积主体。"""
from math import gcd
from fork_find import root,instance
from fork_check import cut,verify
from gauss_pay import D,ordinary,count,run,prefix,plan,power,kernel,bounds,lengths
from gauss_seed import choose,trace


def chain(x,j,n):
    code = min((ordinary(j),plan(j,4)),key=lambda c:len(count(c)))
    y = run(x,code,n)
    assert y==D(x,j,n)
    return y,count(code)


def show(s):
    return (len(s),s.count('s'),max(map(len,s.split('m'))))


def descend(h,K):
    # 只用证明中的充分条件，不以小规模遍历代替证明。
    assert h%2==0 and K%2 and K%9 in (3,6) and K%5 in (2,3)
    for d in range(h//4+1,h//2+1):
        w,P = 1<<(h//2-d),1<<(2*d-h//2)
        assert (4**d)*K*w*w==K<<h
        for j in range(2,h+1):
            if P<8*K*(2*K)**(j-2) or P<4:
                break
            if j>=3 and P**(j-2)<=j*2**(j-1)*K**(j-1):
                break
            if P**j>(3*K)**j*2**(j*(j-1)//2)*w:
                return d,j
    return h,0


def test(g):
    K,h,t,n = instance(g,int((root/f'index-{g}').read_text()))
    p,r,S = t-1,t+1,4*t+1
    l = r.bit_length()
    assert p.bit_length()==l and n%319 and n%5==3
    d = cut(t)
    print('width',g,l,'d',d,'descent',descend(h,K))
    a,b = 2,1
    T = trace(n,a,b)
    assert T==(6+n*3)//5 and (6+2*p)//5==trace(p,a,b)
    base = run(T,ordinary(S),n)
    full = count(ordinary(S))
    w,short,skip,work,bits = prefix(6,5,n,S,3)
    assert base==w
    A = run(w,'sss',n)
    X = run(A,'ss',n)
    assert X!=2 and gcd(A,n)==gcd(X-2,n)==1
    y,old = chain(X,r,n)
    assert y==2 and run(A,ordinary(r),n)==0
    y,twin = chain(A,2*t+1,n)
    assert (y+A)%n==0 and t%16==0
    y,code = chain(X,K,n)
    assert run(y,'s'*h,n)==X
    fork = code+'s'*h
    R,c = power(7,K,r)
    rp = ''.join('s'+'m'*(i=='1') for i in bin(K)[3:])
    assert c==len(rp)
    P,pc = chain(trace(p,2,1),K,p)
    Q,qc,skip2,work2,bits2 = prefix(6,5,p,K,3)
    if len(qc)>len(pc):
        qc,skip2,work2,bits2 = pc,0,0,3
    assert Q==P
    assert verify(n,t,d,pow(R,1<<(h-d),r),run(P,'s'*(h-d),p),X)
    assert (1<<h)**2>r+1 and pow(R,1<<(h-1),r)==r-1 and run(P,'s'*(h-2),p)==0
    print('prefix',skip,work,bits,skip2,work2,bits2)
    # 同时验证不使用模逆的整数起点，给旧式相同的机会。
    W,neg,sk,wo,bi = prefix(-3,1,n,S,3)
    L,minus,skp,wop,bip = prefix(-3,1,p,K,3)
    assert bi==bip==1
    a0 = run(W,'sss',n)
    x0 = run(a0,'ss',n)
    assert gcd(a0,n)==1 and D(a0,2*t+1,n)==n-a0 and D(a0,r,n)==0
    assert D(x0,r,n)==2 and x0!=2
    assert verify(n,t,d,pow(R,1<<(h-d),r),run(L,'s'*(h-d),p),x0)
    print('integer',sk,wo,skp,wop,show(neg),show(minus))
    print('aux',show(rp+'s'*(h-1)),show(pc+'s'*(h-2)),show(qc+'s'*(h-2)))
    for method in ['A','A0','B','C','D','E']:
        dual = method in 'CDE'
        j = h if method=='C' else d
        vp = j-2 if dual else 0
        vr = j-1
        pr = len(rp)+h-j
        pp = len(minus if method=='E' else pc)+h-j if dual else 0
        assert len(neg)==len(short) and len(minus)==len(qc)
        proj = (full if method in ('C','D') else neg)+'s'*(5 if dual or method=='A' else 3)
        ck = fork if dual else twin if method=='B' else old
        G = kernel(len(proj+ck),g)+kernel(pr+vr+pp+vp,l)
        V = kernel(len(ck),g)+kernel(vr+vp,l)
        print(method,show(proj),show(ck),len(proj+ck),pr,vr,pp,vp,G,V,g+l*(1+dual))
        if method=='E':
            # 对照加严到把旧辅助完全免单，列出即使如此能否胜出。
            opt = min(len(old),len(twin))
            print('free-old',kernel(len(neg)+3+opt,g)-G,kernel(opt,g)-V)
            dd,_ = descend(h,K)
            # 再按较短指数从头验证，确保不是截短旧证书。
            assert pow(pow(R,1<<(h-dd),r),1<<(dd-1),r)==r-1
            assert D(run(L,'s'*(h-dd),p),1<<(dd-2),p)==0
            print('shorter',dd,kernel(len(ck),g)+kernel(2*dd-3,l))
    b0 = lengths(g)[1]
    k,_,miss,bad = bounds(n,r,b0)
    assert miss+bad<1
    # 零字整批失败。用事先固定的下一个字演示回退，不估计频率。
    assert choose(0,b0)[0] is None
    assert D(trace(n,1,0),32*S,n)==2
    for i in range(1,256):
        pair,used = choose(i+(1<<b0),b0)
        if pair is not None:
            X = D(trace(n,*pair),32*S,n)
            if X!=2:
                assert D(X,t,n)==X
                break
    else:
        raise AssertionError
    print('retry',2*b0,k,float(1-miss-bad),float((1-miss)/(1-miss-bad)),i,used)


if __name__=='__main__':
    for size in [256,512,1024,2048]:
        test(size)
