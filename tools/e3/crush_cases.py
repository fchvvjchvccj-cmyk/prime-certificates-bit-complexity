"""缺项试验。区分只有局部输入形状的反例和满足正式位长的错误接受。"""
from math import gcd,isqrt
from pathlib import Path
from flint import fmpz
from crush_grid import grid,frob

def mask(t):
    n,C,D=24*t+7,4*t+1,3*t+1
    return (int(gcd(n,2730)==1),int(frob(n)),int(pow(5,2*t,C)==C-1),
            int(pow(5,3*t//2,D)==D-1),int(fmpz(n).is_prime()))

def scan():
    samples={}
    for i in range(1,50001):
        t=8*i
        sig=mask(t)
        samples.setdefault(sig,t)
    for sig,t in sorted(samples.items()):
        print(sig,t,24*t+7)
    n=199**17
    assert (n-7)%192==0
    print('重幂',n,mask((n-7)//24))
    for tag in ['main','mix','scalar']:
        t=int(Path('checkpoints',tag).read_text())
        if tag=='mix':
            C=4*t+1
            k=(isqrt(16*C+9)-5)//8
            assert k>0 and (k+1)*(4*k+1)==C
            print('分解旁证',k+1,4*k+1)
        print('样本',tag,t%5,24*t+7==6*(4*t+1)+1,frob(24*t+7))

def bad():
    P=1<<171
    path=Path('checkpoints/badmain')
    step=5*121*P
    t=1<<766
    t+=(4-t)*pow(P,-1,5)%5*P
    t+=(-7-24*t)*pow(120*P,-1,121)%121*5*P
    if path.exists():
        t=int(path.read_text())
    else:
        while True:
            if gcd(24*t+7,2730)==1 and all(fmpz(a*t+1).is_probable_prime() for a in (4,3)):
                path.write_text(str(t))
                break
            t+=step
    n,C,D=24*t+7,4*t+1,3*t+1
    assert n%121==t%P==0 and t%5==4 and P**9>=C*C and C>=1<<768
    assert gcd(n,2730)==1 and not frob(n)
    assert pow(5,2*t,C)==C-1 and pow(5,3*t//2,D)==D-1
    print('仅主式失败',n.bit_length(),n%121,(n-7)//24,flush=True)
    assert grid(C,P,'badmain')==set()
    # 故意加入一个满足方向的小因子。即便实际检查给出因子，也不能据此拒绝 n。
    C=(1+4*P)*(1+P*(1<<425))
    r=1+4*P
    assert C>=1<<768 and C*C<=P**9 and r**32<=C**9
    assert r in grid(C,P,'trap')

def drop():
    # 保持整数分解和另三项，单独破坏一个条件。反例仅检验压缩层。
    targets={}
    for P in [8,16,32,64,128]:
        for e in range(3,160,2):
            for d in range(3,100,2):
                if gcd(e,d)>1:
                    continue
                for s in range(2,2*d+1,2):
                    if (2+e*s)%d:
                        continue
                    for r in [2,4,6,8,10,12,14,16]:
                        n=(1+e*d*r)*(1+e*s)
                        checks=(n%P==7,e%P==1,d%P==1,P*e*e*d>=4*n)
                        if sum(checks)==3:
                            targets.setdefault(checks.index(False),(P,e,d,r,s,n))
    P,d,r,s=64,65,2,4
    e=next(a for a in range(21,32*65,32) if (2+4*a)%d==0)
    n=(1+e*d*r)*(1+e*s)
    assert gcd(e,d)==1 and n%P==7 and e%P!=1 and d%P==1 and P*e*e*d>=4*n
    targets[1]=(P,e,d,r,s,n)
    print('缺项',targets,flush=True)
    assert len(targets)==4

if __name__=='__main__':
    scan()
    drop()
    bad()
