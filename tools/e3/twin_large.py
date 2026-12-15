"""在冻结时钟阈值以上复核一个可达的合数放行路径。"""
from twin_machine import Tape
k = 16384
b = 2**21+3
n = (1<<b)-1
x = 1 << ((k*((b+1)//k+1)-b+1)//2)
# 基础缩放使 w=2，首个负号在本例对应 D=6。
from twin_check import jac
for i in range(1,30):
    from math import gcd
    if gcd(i,n)==1 and jac(2*i*i+4,n)==-1:
        x *= i
        break
else:
    raise RuntimeError
assert b%5==0 and n%31==0
t = Tape(n,x,k)
print(b,t.N,i,x.bit_length(),flush=True)
assert t.convert()
print('换序',t.scans,flush=True)
assert t.symbols(False)
print('单位',t.scans,flush=True)
t.square()
print('平方',t.scans,flush=True)
assert t.symbols(True)==-1
print('放行',t.scans,t.ambiguities,flush=True)
r = 4*((9*k+3)*t.N+1)
a = b+1+(9*k+3)*t.N
print('生成与验证',a+2*b+25+t.scans*r,a+b+14+t.scans*(r-1))
assert t.symbols(True,1)
print('强化后仍放行',t.scans,a+2*b+25+t.scans*r,a+b+14+t.scans*(r-1))
