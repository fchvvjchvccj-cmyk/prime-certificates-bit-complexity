"""独立有限对照。真实因子和阶只供测试，不传入判据。"""
from sync_gate import *
from sync_lattice import ordinary,window,join
from flint import fmpz
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from probe_tri import row
import json

def order(n,t):
    x,y=2,t%n
    for k in range(1,2*n+4):
        z=(t*y-x)%n
        if (y,z)==(2,t%n):return k
        x,y=y,z

def negative():
    assert order(61,8)==12
    assert [order(q,5066) for q in (13,41,17)]==[12,20,4]
    a,b=dick(5066,755,9061),dick(5066,453,9061)
    assert a and b and a*b%9061==0
    assert dick(8190,1365,5459)==dick(8190,341,1365)==0
    assert dick(8190,341,5459)!=8190%5459
    assert 29*31==899 and all(i%2!=s or i%6!=t for i in range(6) for s,t in [(1,0),(0,1)])
    n=118901521
    assert n==271*541*811
    for q in [271,541,811]:
        assert q%23!=1 and pow(q,11,23)==1 and (n-1)%(q-1)==0
    assert pow(2,2046,2047)==1 and gcd(2046,22)==22
    assert pow(2,48,49)!=1 and pow(2,48,7)==1
    assert pow(2,1093**2-1,1093**2)==1
    assert Ring(51).power((2,1),51)==(2,11)
    print('高斯单坐标',[(q,Ring(q).power((2,1),51)) for q in [3,17]])
    z=Ring(13)
    assert z.mul((2,3),(2,10))==(0,0)
    assert gcd(2*2+3*3,13)>1
    assert z.mul((2,1),(2,12))==(5,0)
    assert 9061==13*17*41 and 41**2<9061 and order(41,5066)==20 and order(13,5066)!=20
    try:join(3,[1,1],[5,5],[1,1])
    except AssertionError:pass
    else:raise AssertionError
    a=Ring(59)
    g=next(a.param(c) for c in range(59) if all(a.power(a.param(c),60//p)!=ONE for p in [2,3,5]))
    w=a.power(g,5)
    assert a.power(w,30)==(58,0) and a.power(w,20)!=ONE and a.power(w,12)==ONE
    assert a.power(a.mul(w,a.power(g,12)),12)!=ONE
    assert a.power(a.mul(w,a.power(g,4)),20)==ONE
    word=format(a.encode(w),'06b')
    assert verify_word(59,word,60,[2,3]) and not verify_word(59,word,60,[2,3,5])
    assert not verify_word(59,word+'0'*200,60,[2,3,5])
    print('末标签',g,w,word)
    for n in range(7,100000,4):
        if not fmpz(n).is_prime() and pow(2,n-1,n)==pow(3,n-1,n)==1 and pow(5,n-1,n)!=1:
            print('末底数',n);break
    for n in range(7,5000,4):
        if not fmpz(n).is_prime() and pow(2,n-1,n)==1:
            print('首个二底',n);break

def compare():
    from joint import verify,leaves,trace
    # 固定奇部，另乘大余块，按同一原字对照两种调度。
    for j in [40,80,160,240]:
        P=1<<j
        A0=P*3**j*5*7*11*13*17
        n=next(v for d in range(1,20000,2) if fmpz(v:=A0*((1<<(2*j))+d)-1).is_prime())
        b=n.bit_length()
        A,tags=smooth(n,b)
        assert n<(A-1)**2 and 4*A<n
        for z in range(300):
            old=Counter()
            word=format(z,f'0{b}b')
            if not verify(n,word,old) or old['长迹']<2:continue
            field,c=repair(n,z,A,tags,b//32)
            if field is None:continue
            assert verify_word(n,field,A,tags)
            t=2*Ring(n).param(int(field,2))[0]%n
            ext=Counter()
            ends=leaves(t,A//4,n,{r:r for r in tags[1:]},ext,'个数')
            r=tags[1]
            assert not trace(ends[r],r,n,ext)
            assert gcd(prod(2-trace(v,4,n,ext) for v in ends.values()),n)==1
            print('同字',j,b,z,len(tags),A.bit_length(),old['长迹'],old['平方'],old['乘'],old['合乘'],c,ext['平方'],ext['乘'],len(ends),flush=True)
            break
        else:raise ArithmeticError('同字搜索上限')
    assert sum(F(1,p*(p-1)) for p in primes(1000) if p>2)+F(1,1000)-F(1,210)<F(227,100)-2

def fields():
    for p in primes(750):
        if p%4!=3 or p<7:continue
        a=Ring(p)
        P=(p+1)&-(p+1)
        group={a.param(t) for t in range(p)}
        assert len(group)==p and ONE not in group
        assert sum(a.power(x,(p+1)//2)==(p-1,0) for x in group)==(p+1)//2
        for t in range(p):
            x=a.param(t)
            assert a.encode(x)==t
            assert a.power(x,(p+1)//2)==(jacobi(t*t+1,p)%p,0)
        A,tags=smooth(p,50)
        for t in range(p):
            valid=verify_word(p,format(t,f'0{p.bit_length()}b'),A,tags)
            x=a.param(t)
            assert valid==(a.power(x,A)==ONE and all(a.power(x,A//r)!=ONE for r in tags))
        # 同步对数从根开始穷举全部可能投影。
        w=next(x for x in group if a.power(x,P//2)==(p-1,0))
        for i in range(P):assert a.log(w,a.power(w,i),P.bit_length()-1)==i
    for p in [59,419,839,1259,3779,5039,9240-1]:
        if not fmpz(p).is_prime():continue
        b=p.bit_length()
        A,tags=smooth(p,1000)
        for t in [2,3,12]:
            costs=[]
            ok=0
            for z in range(2**b):
                w,c=repair(p,z,A,tags,t)
                if w:ok+=1
                costs.append(c['投影'])
            print('原字',p,t,ok,2**b,sum(costs)/len(costs))
    for n in range(11,1500,4):
        if fmpz(n).is_prime():continue
        P=(n+1)&-(n+1)
        for c in range(n):
            word=format(c,f'0{n.bit_length()}b')
            if verify_word(n,word,P,[2]):
                for q in primes(n):
                    if n%q==0:assert (q-(1 if q%4==1 else -1))%P==0
                assert synced(n,word,5)[0]!='素数'

def crt():
    for b,j in [(65,15),(97,22),(129,30),(161,37)]:
        n=next(n for i in range(3,5000,2) if (n:=(1<<(b-1))+(i<<j)-1) and fmpz(n).is_prime())
        w,_=repair(n,0,1<<j,[2],100)
        s=Counter()
        assert ordinary(n,w,isqrt(b**3),15,s)=='素数'
        print('普通',b,j,n,s)
    for n,P,L in [(142424744813567,1024,45000),(31372679031091650559,8192,2750000)]:
        assert (n+1)&-(n+1)==P
        for forced in (True,False):
            s=Counter()
            # 单独测试给定下界的一元格。立方样例的公开下界来自 q³=n 的恒等式。
            x=window(n,P,-1,L,2*L,[((n-1)//2,1,L//2),((n+1)//P,-1,L//P)],11,s,forced)
            assert x**3==n and s['载体数']==3
            print('三模',n,x,s,forced)

def bound():
    for d,fold,size in [(20,'',168),(25,'upper/',192)]:
        rows=[line.split() for line in Path('logs/'+('check' if d==20 else 'ucheck')).read_text().splitlines()]
        assert sorted(int(i) for i,_,_ in rows)==list(range(size))
        for i,l,v in rows:
            a,b,c=json.loads(Path(f'{fold}checkpoints/joint-{i}.json').read_text())
            assert len(a)==int(l) and F(b)==F(v)>0
        print('连续',d,size,sum(int(l) for _,l,_ in rows),min(F(v) for _,_,v in rows))
    for d,k,m,l,a,b,s in [(20,34,32,42,12,12,F(264,205)),(25,42,40,58,15,18,F(643,482))]:
        for h,z,path in [(a,b,list(range(l,l+m))),(k,0,list(range(3*k,0,-3)))]:
            A,u,v,w=row(h,z,path)
            gain=A+min(u,v)*s-w*F(d,100)
            assert gain>=0
            print('支撑',d,sum(path),A,u,v,w,gain)
    for u,d,h in [(F(1,4),512,103),(F(6,25),999,198)]:
        margin=2*h*(d+1)-(6+(F(1,5) if d==512 else F(1,4))-u+F(1,1000))*h*(h+1)-u*(d-h)*(d+1-h)
        assert margin>0
        print('小窗',d,h,margin)
    for vals in [(3,5,7),(5,13),(2,3,5)]:
        for sign in [False,True]:
            T=counts(vals,12,sign)
            for b in range(13):
                assert T[b]==sum(1 for ex in product(*(range(-b if sign else 0,b+1) for _ in vals))
                    if sum(abs(i)*(p-1).bit_length() for i,p in zip(ex,vals))<=b)
if __name__=='__main__':
    negative()
    crt()
    fields()
    bound()
    compare()
