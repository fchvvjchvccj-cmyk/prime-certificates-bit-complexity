"""用未提供分解的输入测试全环二部同步。外部素性只作真值对照。"""
from sync_gate import *
from flint import fmpz
import json,sys
from pathlib import Path

def case(b,j,y):
    path=Path(f'checkpoints/global-{b}.json')
    if path.exists():
        data=json.loads(path.read_text())
        n=data['n']
    else:
        M=next(m for i in range(3,500000,2) if (m:=(1<<(b-1-j))+i)
               and i%(1<<j) not in [1,(1<<j)-1] and fmpz(m).is_prime() and fmpz((m<<j)-1).is_prime())
        n=(M<<j)-1
    P=1<<j
    w,cost=repair(n,0,P,[2],100)
    result,stats=synced(n,w,y)
    assert result=='素数',(b,result)
    M=(n+1)//P
    assert n.bit_length()==b and M%P not in (1,P-1) and M%2
    assert fmpz(n).is_prime() and fmpz(M).is_prime()
    ps=[p for p in primes(y) if p%4==1]
    bound=prepare(ps,b,True)(n)
    assert bound*(P-1)**3>n*P
    out=dict(b=b,j=j,y=y,n=n,r=M%P,m=len(ps),bound=bound,word=w,cost=cost,stats=stats)
    if path.exists():assert out==data
    else:
        t=path.with_suffix('.part')
        t.write_text(json.dumps(out))
        t.replace(path)
    print(b,j,y,len(ps),M%P,bound,stats,cost,flush=True)
if __name__=='__main__':
    case(*map(int,sys.argv[1:]))
