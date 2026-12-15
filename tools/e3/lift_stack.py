"""云端调用列扫描器，退出后独立核对栈上因子与时钟。"""
from pathlib import Path
from ctypes import CDLL,c_ubyte,c_uint16,c_uint64
from lift_elim import solve
run=CDLL('./stack.so').simulate

def sim(n,tag=None,coins=False,cert=b''):
    b=n.bit_length()
    bits=(c_ubyte*b)(*((n>>i)&1 for i in range(b)))
    W=(b+15)//16+1
    res=(c_uint16*W)()
    clock=(c_uint64*5)()
    route=run(b,bits,res,clock,int(coins),len(cert),cert)
    pre,scans,ticks,stop,seen=clock
    assert stop==ticks+(0 if route<0 else (1 if coins else 2))
    assert seen==(cert[0]+1 if route>=0 and cert and not coins else 0)
    assert pre==b+2+3*320*W and ticks==pre+(4*320*W+2)*scans
    f=sum(x<<(16*i) for i,x in enumerate(res))
    if route>=0:
        assert 1<f<n and n%f==0
    if tag is not None:
        print(tag,b,route,pre,scans,ticks,stop if route>=0 else '转后继',flush=True)
    return route,f

for i in range(5):
    n=int(Path('checkpoints',str(i)+'.n').read_text())
    route,f=sim(n,i)
    if i in (0,1):
        assert route>=0 and f==solve(n)[0][3]
        assert sim(n,'制证拒绝',True)==(route,f)
        for tail in (b'\x00',b'\x01'*100000):
            assert sim(n,'任意尾部',False,tail)==(route,f)
for n in range(1,2049):
    sim(n)
print('小数回归通过')
