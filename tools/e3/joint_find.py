"""只从输入与公平字重建搜索界，保留每个二部层的分离机会。"""
from joint_stage import *
from pathlib import Path
import json

def search(n,z,U,c):
    P,M,e=shape(n)
    b=n.bit_length()
    d=smooth(b)
    blocks=[M]
    support=set()
    for j in range(b//32):
        c['位置']+=1
        for g in probe(M,P,d,z+5*j,U,c):
            if g==1:continue
            c['命中']+=1
            if g==M:c['全环']+=1
            blocks=split(M,g,blocks,c)
            support.add(g)
            for x in blocks:
                if not any(gcd(x,t)>1 for t in support):continue
                p=pure(x)
                if p and p*p<=M and M%p==0 and p%P in (1,P-1):return p
    return None

if __name__=='__main__':
    for path in sorted(Path('checkpoints').glob('sample-*.json')):
        a=json.loads(path.read_text())
        n,z=a['n'],a['z']
        if a['p']==1:continue
        for U in [1,2*n.bit_length()]:
            if U>1 and a['stats']['剩余']==1:continue
            c=Counter()
            p=search(n,z,U,c)
            if U==1 and a['stats']['剩余']>1 and not p:
                print(path.stem,U,'未中',c,flush=True)
            else:
                assert p==a['p']
                print(path.stem,U,'取得',c,flush=True)
    print('完成')
