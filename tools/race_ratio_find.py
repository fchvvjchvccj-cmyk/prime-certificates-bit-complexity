"""搜寻固定公差族。预选只负责造题，不参与盲验。"""
from flint import fmpz
from math import isqrt
from pathlib import Path
from sys import argv
from race_ratio import shape

def find(b,a):
    path=Path('../checkpoints')/('n-%d-%d'%(b,a))
    if path.exists():return int(path.read_text())
    h=1<<a
    x=isqrt((1<<(b-1))//6)+1
    t=x//h+1
    t+=(((-2*pow(h,-1,63)-t)*pow(2,-1,63))%63)*2
    if not t%2:t+=63
    while h*t%5!=2:t+=126
    off=Path(str(path)+'.step')
    if off.exists():t=int(off.read_text())
    mods=[r for r in range(7,256) if fmpz(r).is_prime()]
    sieve=[(r,{j for j in range(r) if ((3*h*j+1)*(6*h*h*j*j+8*h*j+3))%r==0}) for r in mods]
    for i in range(5000000):
        if i and i%100000==0:off.write_text(str(t))
        if all(t%r not in s for r,s in sieve):
            x=h*t
            q=3*x+1
            if fmpz(q).is_probable_prime():
                n=2*(x+1)*q+1
                if n.bit_length()!=b:break
                if not fmpz(x+1).is_probable_prime() and fmpz(n).is_probable_prime():
                    assert shape(n)==(x+1,q,h)
                    tmp=Path(str(path)+'.partial')
                    tmp.write_text(str(n))
                    tmp.replace(path)
                    print("candidate",b,a,i,n,flush=True)
                    return n
        t+=630
    raise ValueError((b,a))

if __name__=="__main__":
    for item in argv[1:]:
        b,a=map(int,item.split('/'))
        print("stored",b,a,find(b,a).bit_length())
