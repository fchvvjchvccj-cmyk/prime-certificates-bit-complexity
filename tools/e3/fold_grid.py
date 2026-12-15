"""只以可能素性筛选公开输入，终检用两幂和整数格。"""
from math import isqrt
from pathlib import Path
from flint import fmpz
from fold_window import grid
from sys import argv

P=2**141
B=2**176
a=1+P//2+P*P//2
lo=2**627+a
lo+=((2-lo)%3)*P**2
step=3*P**2

def pick():
    path=Path('checkpoints/positive')
    if path.exists():
        return int(path.read_text())
    rules=[]
    for r in range(5,16000,2):
        if any(r%d==0 for d in range(3,isqrt(r)+1,2)):
            continue
        for s,b in [(P,1),(P*P,P+1)]:
            rules.append((r,(-((s*lo+b)*pow(s*step,-1,r)))%r))
    size=50000
    last=Path('checkpoints/next')
    start=int(last.read_text()) if last.exists() else 0
    for base in range(start,20000000,size):
        bits=bytearray(b'\1')*size
        for r,i in rules:
            l=(i-base)%r
            bits[l::r]=bytes((size-1-l)//r+1)
        i=bits.find(1)
        while i>=0:
            t=lo+step*(i+base)
            C=1+P*t
            n=1+P*C
            if fmpz(n).is_probable_prime() and fmpz(C).is_probable_prime():
                path.write_text(str(t))
                return t
            i=bits.find(1,i+1)
        last.write_text(str(base+size))
    raise RuntimeError

def verify(t,limit=None):
    C=1+P*t
    n=1+P*C
    assert (t-a)%(P*P)==0 and t%3==2 and n%12==C%12==5
    assert n.bit_length()==910 and C.bit_length()==769
    assert 64*n<=P**4*B**2 and 4096*n*n<=P**13
    Y=3*pow(pow(3,t,n),P,n)%n
    assert Y!=3 and pow(Y,P//2,n)==n-1 and pow(3,P//2*t,C)==C-1
    print('索引、位长、指数', (t-lo)//step,n.bit_length(),C.bit_length(),t.bit_length(),flush=True)
    # 对每窗另验行列式。用 176/769 替换阈值会漏掉边界，故直接传入二进制上限。
    for l in range(0,176,4):
        assert 33**33*2**(528+56*(769-l)+650*(l+4))<P**1056
    ans=grid(C,P,'fold',32,7,(176,1),limit=limit)
    assert ans==set() or (limit and ans is None)

if __name__=='__main__':
    verify(pick(),int(argv[1]) if len(argv)>1 else None)
