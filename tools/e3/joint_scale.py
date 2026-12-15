"""可复现的长乘子、全平滑和两阶段探测样本。伪素筛只选样，所有接受均另验。"""
from joint_stage import *
from random import Random
from pathlib import Path
from time import perf_counter
import sys,json

def sample(j,kind):
    rng=Random(410000+j+kind*1000)
    P=1<<j
    L=6*j
    r=next(i for i in range(L+1,2*L,2) if fmpz(i).is_prime())
    primes=[i for i in range(3,L-20 if (j,kind)==(256,3) else L,2) if fmpz(i).is_prime()]
    p=1
    u=1
    if kind:
        for _ in range(8000):
            u=r if kind==2 else 1
            rng.shuffle(primes)
            for t in primes:
                if u.bit_length()>=j//2:break
                u*=t
            p=P*u+1
            if fmpz(p).is_probable_prime() and certify(p):break
        else:raise ArithmeticError('辅助选样上限')
    base=p**(2 if kind==3 else 1)
    for _ in range(24000):
        M=base*3*5
        while M.bit_length()<5*j-18:
            M*=rng.choice([3,5,7,11,13,17,19,23,29,31,37,41])
        n=P*M+(1 if j!=192 else -1)
        if M%P not in [1,P-1] and fmpz(n).is_probable_prime():break
    else:raise ArithmeticError('主选样上限')
    b=n.bit_length()
    d=smooth(b)
    tags=factors(M,b,Counter())
    assert M//prod(tags.values())==base
    for attempt in range(64):
        z=rng.getrandbits(b)
        word=format(z,f'0{b}b')
        c=Counter()
        if verify(n,word,c) and c['长迹']>=2:break
    else:raise ArithmeticError('多迹上限')
    stats={}
    for how in ('个数','位长','收益'):
        start=perf_counter()
        c=Counter()
        assert verify(n,word,c,how)
        stats[how]=[c,perf_counter()-start]
    if kind:
        loss=u//gcd(u,d)
        assert loss==(r if kind==2 else 1)
        c=Counter()
        for i in range(b//32):
            G=next(probe(M,P,d,z+5*i,loss,c,1))
            if G%p==0:break
        else:raise ArithmeticError('分离上限')
        blocks=split(M,G,[M],c)
        assert base in blocks and pure(base)==p
        c['探针']=i+1
        stats['批次']=c
        stats['原始']=sum(next(probe(M,P,1,z+5*i,1,Counter(),1))%p==0 for i in range(b//32))
        stats['剩余']=loss
    print(j,kind,b,u.bit_length(),len(tags),stats,flush=True)
    return dict(n=n,p=p,u=u,z=z,stats=stats)

if __name__=='__main__':
    j=int(sys.argv[1])
    for kind in range(4):
        path=Path(f'checkpoints/sample-{j}-{kind}.json')
        if path.exists():
            a=json.loads(path.read_text())
            assert verify(a['n'],format(a['z'],f"0{a['n'].bit_length()}b"),Counter())
            continue
        a=sample(j,kind)
        tmp=path.with_suffix('.tmp')
        tmp.write_text(json.dumps(a))
        tmp.replace(path)
