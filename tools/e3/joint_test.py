"""独立递推、混合位置、未知块、恶意分量、旧格精确后备与同输入账。"""
from joint_stage import *
from itertools import product
from pathlib import Path
from probe import run_lattice
import json

def linear(t,k,n):
    u,v=2,t%n
    for _ in range(k):u,v=v,(t*v-u)%n
    return u

def local():
    total=0
    for p in [41,59,61,71,79,83,89,101,109,131,151,181,211,241]:
        P,M,e=shape(p)
        tgs=factors(M,300,Counter())
        k=P*M//4
        masks={}
        for r in [1,*tgs]:
            v=[int(linear(t,k//r,p)==0) for t in range(p)]
            assert sum(v)==k//r
            masks[r]=v
        for t in range(p):
            assert masks[1][t]==int(fmpz(t+2).jacobi(p)==-1 and fmpz(t-2).jacobi(p)==-e)
            for how in ['位长','个数','收益']:
                xs=leaves(t,k,p,tgs,Counter(),how)
                assert all(xs[r]==linear(t,k//r,p) for r in tgs)
        for s in product(masks,repeat=4):
            z=sum(all(masks[r][(t+5*i)%p] for i,r in enumerate(s)) for t in range(p))
            den=prod(s)*p**4
            assert (z*den-p*k**4)**2<=p*(40*den)**2
            total+=1
    print('混合',total)
    for p in [3,5,7,11,13,17,19]:
        for r in [3,5,9,15,21,25]:
            if r%p==0:continue
            assert all(not linear(t,r,p**3)==0 for t in range(p,p**3,p))
    for p in [7,13,17,19,23,29,31,41]:
        s=1 if p%4==1 else -1
        a=p-s
        while not a%2:a//=2
        for B in [4,8,16,32]:
            for t in range(p):
                maximal=linear(t,B*a//4,p)==0
                for d in [1,3,5,15,21]:
                    if not linear(t,B*d//4,p):assert maximal
                if (p-s)%B:assert not maximal
    for p,o in [(13,12),(41,20),(17,4)]:
        assert next(i for i in range(1,p+2) if linear(5066,i,p)==2)==o
    assert [linear(5066,k,9061) for k in (2265,755,453)]==[0,4182,6188]
    assert not 4182*6188%9061 and 9061%59 and 9061%61
    assert linear(8,15,61)==0 and linear(8,3,61)==0 and linear(8,5,61)
    assert next(i for i in range(1,61) if linear(8,i,61)==2)==12
    print('重数、包络、方向和合成块通过')

def fallback():
    for n in range(101,350,2):
        A=8
        for r in (1,3,5,7):
            assert bool(recover(n,A,r,Counter()))==any(n%i==0 and i%A==r for i in range(2,isqrt(n)+1))
    import joint
    fn=joint.short
    joint.short=lambda B,ok:fn(B,ok,True)
    try:
        P=2**128
        a=P+1
        n=a*(3*P+1)
        c=Counter()
        assert a in run_lattice(n,P,P,1,2,3,(54,100),c,'精确')
        print('强制后备',c)
    finally:joint.short=fn
    for z in range(200):
        for k in range(1,80):assert trace(z,k,231,Counter())==linear(z,k,231)

def large():
    for i in sorted(Path('checkpoints').glob('sample-*.json')):
        data=json.loads(i.read_text())
        n,p,u,z=map(data.get,['n','p','u','z'])
        b=n.bit_length()
        P,M,e=shape(n)
        tags=factors(M,b,Counter())
        assert all(fmpz(r).is_prime() for r in tags)
        base=M//prod(tags.values())
        assert base in [p,p**2] and (p==1 or certify(p) and p==P*u+1)
        word=format(z,f'0{b}b')
        for bad in (word+'0',word[1:],word[:-1]+'a'):
            assert not verify(n,bad,Counter())
        c=Counter()
        assert verify(n,word,c) and c['长迹']>1
        assert not verify(n,word,Counter(),cap=c['位置']-1)
        idx=P*M//4
        direct=Counter()
        left=set(tags)
        for k in range(c['位置']):
            t=z+5*k
            if dick(t,idx,n):continue
            left={r for r in left if not trace(t,idx//r,n,direct)}
        assert not left
        if p>1:
            d=smooth(b)
            U=u//gcd(u,d)
            assert U==data['stats']['剩余']
            step=data['stats']['批次']['探针']-1
            t=z+5*step
            assert not dick(t,P*d*U//4,p)
            if U>1:assert dick(t,P*d//4,p)
            assert not any(next(probe(M,P,1,z+5*k,1,Counter(),1))%p==0 for k in range(b//32))
        print(i.stem,b,u.bit_length(),c['位置'],c['长迹'],c['平方'],c['乘'],direct['乘']+direct['平方'])
    # 用固定小二部测试远离八次根的全平滑族。
    for a in range(50,500):
        n=8*3**a*5+1
        if fmpz(n).is_probable_prime() and verify(n,'0'*n.bit_length(),Counter()):
            print('小二部',a,n.bit_length());break
    else:raise ArithmeticError('小二部')
if __name__=='__main__':
    local()
    fallback()
    large()
    for j in [2,4,5,8,10,11,14,16,17]:
        U=36**j
        n=U*U+U-1
        t=-pow(13,-1,n)%n
        y=dick(t,(n+1)//12,n)
        assert (y*y%n==3)==(dick(t,(n+1)//6,n)==1)
        assert isqrt(n)==U and n%(U-1)==1
        if y*y%n==3:print('三标签',j,n.bit_length(),y)
    from joint_fast import fast,sc,F
    for x,y,d in [(48,54,2),(33,35,10),(41,50,12)]:
        p=tuple(F(t,100) for t in (x,y,-d))
        tr,weights=fast(p,True)
        rows=sc.forms(p,True,tr)
        slack=-max(sum((rows[i]*z for i,z in weights),sc.vec(0)))
        assert slack>0 and min(z for i,z in weights)>=0
        print('压力点',x,y,d,slack)
