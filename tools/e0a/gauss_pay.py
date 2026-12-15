"""按公开指数重放主迹，分开整数前缀、归一化、全宽平方、一般乘积与辅助费用。"""
from math import gcd, isqrt
from fractions import Fraction as Q
from pathlib import Path
from sys import argv
from gauss_seed import source, trace, lengths, bounds
from twin_race import kernel, jacobi, D, Graph, power, grid
from twin_cut import plan, step


def ordinary(m):
    assert m>3 and m&1
    w = (isqrt(5*m*m)-m)//2
    d,e = m-w,2*w-m
    code = 'i'
    while d!=e:
        if d<e:
            d,e = e,d
            code += 'x'
        if d<=4*e:
            d -= e
            code += 'a'
        elif d%2==0:
            d //= 2
            code += 'l'
        elif e%2:
            d = (d-e)//2
            code += 't'
        else:
            e //= 2
            code += 'r'
    return code+'e'+('b'+bin(d)[3:-1]+'z' if d>1 else '')


def count(code):
    # 按指令记平方，最大连续平方指固定发射顺序中的连续区段。
    pattern = dict(i='s',x='',a='m',l='sm',r='sm',t='sm',e='m',b='s',z='m',s='s')
    pattern.update({'0':'sm','1':'sm','3':'sm','5':'smm'})
    return ''.join(pattern[c] for c in code)


def run(t,code,n):
    state = t,0,0
    for c in code:
        state = step(state,c,n)
    return state[0]


def prefix(U,V,n,m,h):
    # 生成短有理数的三项整数迹，归一化前不在模 n 的大帧上做乘法。
    code = ordinary(m)
    i,j = 1,0
    end = paid = 0
    g = n.bit_length()
    assert V.bit_length()<=h and (abs(U)<=2*V or abs(U).bit_length()<h)
    for k,c in enumerate(code):
        if c=='e':
            break
        ii,jj = {'i':(2,1),'x':(j,i),'a':(i,i+j),'l':(2*i,j),
                 't':(2*i,i+j),'r':(i,2*j)}[c]
        if max(ii,jj)*h+2>g:
            break
        i,j,end = ii,jj,k+1
    # 用相邻二进制递推，累计所有整数乘法的被乘数上界。
    def mul(x,y):
        nonlocal paid
        paid += abs(x).bit_length()*abs(y).bit_length()
        return x*y
    def exact(v):
        if v==0:
            return 2,1
        if v==1:
            return U,V
        a,b,w = U,mul(U,U)-2*mul(V,V),V
        for bit in bin(v)[3:]:
            z = mul(w,w)
            ab = mul(a,b)-mul(z,U)
            if bit=='0':
                a,b,w = mul(a,a)-2*z,ab,z
            else:
                w = mul(z,V)
                a,b = ab,mul(b,b)-2*mul(w,V)
        return a,w
    if end:
        indices = (i,j,abs(i-j))
    else:
        indices = (1,0,0)
    # 共用 V^max 作分母，以一次逆元和逐位精确除法求所有模值。
    p = max(indices)
    den = exact(p)[1]
    inv = pow(n,-1,den) if den>1 else 0
    def reduce(q):
        a,v = exact(q)
        num = mul(a,den//v)
        shift = -num*inv%den
        assert (num+shift*n)%den==0
        return ((num+shift*n)//den)%n
    state = tuple(reduce(q) for q in indices) if end else (reduce(1),0,0)
    for c in code[end:]:
        state = step(state,c,n)
    assert state[0]==D(U*pow(V,-1,n)%n,m,n)
    return state[0],count(code[end:]),len(count(code[:end])),paid,den.bit_length()


def tw(a,b,u):
    # 固定负号乘平方，不再逐样本做 Jacobi。
    x,y = a*a-b*b,2*a*b
    return u*x-y,x+u*y


def rot(a,b,F,n):
    # 连续二倍时共用余弦和正弦，避免重投影。小 F 时直接做整数预旋转。
    j = F.bit_length()-2
    if F<=32:
        for _ in range(j):
            a,b = a*a-b*b,2*a*b
        return -4*a*b,a*a+b*b,''
    z = pow(a*a+b*b,-1,n)
    x,y = (a*a-b*b)*z%n,(2*a*b)*z%n
    for _ in range(j):
        x,y = (2*x*x-1)%n,2*x*y%n
    return -2*y,1,'sm'*j


def runone(key):
    n,F,r = source(key)
    l,g = r.bit_length(),n.bit_length()
    assert 5*F<4*r+4 and n+1==F*r*(4*r-3)
    a,b = map(int,Path(f'checkpoints/prime-{key}').read_text().split())
    assert a*b and gcd(2*a*b*(a*a+b*b),n)==1
    h,d = lengths(g)
    k,L,miss,bad = bounds(n,r,d)
    u = 6 if key==962 else 2
    assert jacobi(1+u*u,n)==-1
    q = 3 if key==962 else 2
    ell = 1
    while q**(10*ell)<r**3:
        ell += 1
    H = q**ell
    assert (r-1)%H==0 and gcd(q,r)==1 and grid(r,H)
    if q==2:
        assert r%12==5 and jacobi(3,r)==-1
    exp = (r-1)//H
    z,pro = power(2 if q==3 else 3,exp,r)
    j = (q-1)*(ell-1)+(q==3)
    if q==2:
        assert pow(z,H//2,r)==r-1
    else:
        w = pow(z,H//3,r)
        assert (w*w+w+1)%r==0
    m,S = 2*r-1,4*r-3
    K = F*S//2
    t = trace(n,a,b)
    X = D(t,2*K,n)
    A = ((a*a+b*b)*D(t,K+1,n)-(a*a-b*b)*D(t,K,n))*pow(2*a*b,-1,n)%n
    assert D(A,r,n)==0 and (A*A+X-2)%n==0 and X!=2
    print('key',key,g,l,'aux',pro,j,'squares',exp.bit_length()-1,ell-1+(q==3),
          'wire',g+l,'seed',2*h,2*d,'lower',float(1-miss-bad))
    for mode in ['A','B','C','D','E','Twist','Fixed','OldFixed']:
        smooth = mode in ('B','E','Twist','Fixed','OldFixed') and key!=962
        x,y = a,b
        fee = ''
        if mode=='Twist':
            x,y = tw(a,b,u)
        if mode=='Fixed':
            x,y = u,1
        if mode=='OldFixed':
            U = -(7 if key==962 else 1)**2-2
            w,fee,cut,small,den = prefix(U,1,n,S,abs(U).bit_length()+1)
        elif mode in ('A','B','C'):
            U,V = (-(7 if key==962 else 1)**2-2),1
            assert jacobi(2-U,n)==-1
            w = run(U,ordinary(S),n)
            fee = count(ordinary(S))
            cut = small = den = 0
        else:
            U,V = 2*(x*x-y*y),x*x+y*y
            if mode=='E':
                U,V,fee = rot(a,b,F,n)
            if mode=='E' and F>32:
                w = run(U,ordinary(S),n)
                fee += count(ordinary(S))
                cut = small = den = 0
            else:
                ht = {'D':d,'E':16*d,'Twist':2*d+(u*u+1).bit_length(),'Fixed':V.bit_length()}[mode]
                w,c,cut,small,den = prefix(U,V,n,S,ht)
                fee += c
        if mode!='E':
            steps = F.bit_length()-(1 if mode in ('C','D') else 3)
            w = run(w,'s'*steps,n)
            fee += 's'*steps
        if mode=='E':
            assert w in [A,(-A)%n]
        if mode=='D':
            assert w==X
        e = m if smooth else r
        code = plan(e,4) if smooth else ordinary(e)
        cost = count(code)
        z0 = run(w,code,n)
        assert z0==D(w,e,n)
        graph = Graph(n)
        assert graph.exp((w,0),e,smooth)[0]==z0 and graph.cost==len(cost)
        if mode in ('C','D'):
            assert z0==2 and w!=2
        elif smooth:
            assert F==32 and (r-1)%(F//2)==0 and (z0+w)%n==0 and gcd(w,n)==1
        else:
            assert z0==0 and w!=0
        ps,vs = len(fee),len(cost)
        streak = max(map(len,(fee+cost).split('m')))
        ntr = Q(r,r-1)
        square = Q(2*n*r,(n+1)*(r-1))
        if mode in ('A','B','C'):
            gen = (ps+vs)*ntr+square
        elif mode in ('Fixed','OldFixed'):
            gen = Q(ps+vs)
        else:
            gen = (ps+vs)*(1-miss)/(1-miss-bad)
        print(mode,ps,vs,'sq',fee.count('s'),cost.count('s'),'run',streak,
              'cut',cut,small,den,'gen',pro+j+ps+vs+(mode in ('A','B','C')),
              'ver',j+vs,'core',round(kernel(gen,g)+kernel(pro+j,l)),kernel(vs,g)+kernel(j,l),flush=True)


if __name__=='__main__':
    for item in argv[1:]:
        runone(int(item))
