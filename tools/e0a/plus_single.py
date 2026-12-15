"""只在一个固定辅助宽度内找一例，然后在无概率筛路径上验收。"""
from flint import fmpz
from pathlib import Path


def replay(k):
    B = 1<<80
    s = B*k
    h = s*s+s+1
    n = h**4-h*h+1
    assert k%2 and B>16*k*k and s%5==1
    z = pow(5,k*(s+1),h)
    assert pow(z,B//2,h)==h-1
    g = 2
    x = g
    for v in [3,6,7,5,2,0]:
        x = pow(x,s,n)*pow(g,v,n)%n
    assert x==pow(g,h**3-h,n)
    y = pow(x,s,n)
    w = pow(y,s,n)
    assert x!=1 and x*y*w%n==1
    print('scalar',k,h.bit_length(),n.bit_length(),k.bit_count())


def first():
    path = Path('checkpoints/one')
    if path.exists():
        replay(int(path.read_text()))
        return
    for k in range(1,1000000,10):
        s = k<<80
        h = s*s+s+1
        n = h**4-h*h+1
        if fmpz(h).is_probable_prime() and fmpz(n).is_probable_prime() and pow(2,h**3-h,n)!=1:
            replay(k)
            path.write_text(str(k))
            return
    print('exhausted')


if __name__=='__main__':
    first()
