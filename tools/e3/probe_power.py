"""在已保存的同一个输入、随机字和证书上验完整重数路径。"""
from probe import *
from pathlib import Path
import json

for j in (128,192,256):
    row=json.loads(Path(f"checkpoints/scale-{j}.json").read_text())
    n,word=row["n"],row["word"]
    P,M,a=shape(n)
    p,s,t=unpack(n,word)
    gen,ver=Counter(),Counter()
    assert generate(n,row["z"],row["d"],gen)==word
    assert verify(n,word,ver)
    assert ver["重数"]>=2 and ver["主窗"]==ver["辅窗"]==0
    A=P*p**ver["重数"]
    assert A**3>=n
    for key in ("主乘","辅乘","探乘","筛选","符号","探测","细分"):
        assert gen[key]==row["self"].get(key,0)
    print(j,A.bit_length(),n<(A-1)**2,ver,flush=True)
    # 直接构造要求大模数的正负两向合数，确认小端被短商捕获。
    for u,v in [(1,-2),(-2,-3),(3,5)]:
        m=abs((1+A*u)*(1+A*v))
        fs=known(m,A,P,Counter(),"主")
        assert fs and all(m%f==0 for f in fs)
