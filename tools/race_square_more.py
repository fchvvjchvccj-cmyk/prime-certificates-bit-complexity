"""刻意构造能进入判别式检查的公开输入，避免只测到首位拒绝。"""
from race_square import *
from ast import literal_eval
from pathlib import Path
from flint import fmpz

for base,case in [(2,10),(8,11)]:
    (h,s,kind,ix),v=literal_eval(Path(f'../checkpoints/case{base}').read_text())
    m=1<<h
    k=len(ix)
    P=prod(plan(v,s,h,kind,3,ix)[0])
    b=m**(2*k+1)//(200*P*P)
    for i in range(100000):
        u=b+2*i
        n=1+P*(u*P+4*isqrt(u)+2-(u*P)%4)
        if n%8 not in (3,5) or not fmpz(n).is_probable_prime():continue
        a=plan(n,s,h,kind,3,ix)
        if a and a[1][1] and blind(n,s,h,kind,3,ix,2,False):
            print(case,n.bit_length(),a[1])
            Path(f'../checkpoints/case{case}').write_text(repr(((h,s,kind,ix),n)))
            break
    else:print('miss',case)
