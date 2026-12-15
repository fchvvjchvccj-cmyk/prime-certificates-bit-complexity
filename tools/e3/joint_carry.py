"""尝试首位提升。公开输入只含 n，候选必须重乘。"""
from math import isqrt
from time import monotonic
from resource import getrusage,RUSAGE_SELF
from pathlib import Path
from flint import fmpz_poly
from lift_grid import read,digits
import json
def scan(n):
    P,C,t=read(n)
    j=P.bit_length()-1
    assert (2*n)**2<=P**13
    u=digits(P,t)[0]
    r0=calls=0
    x=fmpz_poly([0,1])
    E=1+P*x
    start=monotonic()
    for h in range(-1,j+1):
        a=u-h*P
        if a>=0:
            continue
        z=isqrt(-a)
        for r in (z+1,z+2):
            b=a+r*(r-1)
            if b<2:
                continue
            r0+=1
            G=(1+P*E*r)*(1+P*E*(1+P*(b-x)-r))-n
            assert G.degree()==3 and int(G[3])==-P**5*r
            for k,_ in G.roots():
                calls+=1
                k=int(k)
                l=b-k
                if min(l,k)<1:
                    continue
                s=1+P*l-r
                e=1+P*k
                f,g=1+P*e*r,1+P*e*s
                if r<=s and 1<f<n and f*g==n and C%e==0:
                    return dict(j=j,bits=n.bit_length(),h=h,count=r0,roots=calls,elapsed=monotonic()-start,
                                rss=getrusage(RUSAGE_SELF).ru_maxrss,found=[k,l,r,s,f,g],
                                old=[t%P==P//2+1,P//4<=t//P%P<=3*P//4],front=[n%25,n%121])
    return dict(count=r0,roots=calls,found=[])
if __name__=='__main__':
    for i in range(35):
        n=int(Path('checkpoints',str(i)+'.n').read_text())
        a=scan(n)
        path=Path('checkpoints',f'carry{i}.json')
        if path.exists():
            assert json.loads(path.read_text())['found']==a['found']
        else:
            tmp=path.with_suffix('.tmp')
            tmp.write_text(json.dumps(a))
            tmp.replace(path)
        print(i,a.get('h'),a['count'],a['roots'],bool(a['found']),flush=True)
