"""按尺度逐份落盘。筛素只用来选样，验收依赖一元关系和迹门。"""
from probe import *
from random import Random
from pathlib import Path
import sys,json

def make(j):
    P=2**j
    eps,s={128:(1,-1),192:(-1,1),256:(1,1)}[j]
    u=1
    while gcd(P+eps,u)!=1 or not fmpz(P*u+s).is_probable_prime():u+=2
    p=P*u+s
    # 使 M 同时含 p²，u 整除 M−1；d 可从公开的 M−1 读取。
    h=P**6//(8*p*p*u)
    h+=h%2
    for _ in range(100000):
        M=p*p*(1+u*h)
        n=P*M+eps
        if fmpz(n).is_probable_prime():break
        h+=2
    else:raise ArithmeticError("试样上限")
    return n,p,h

def test(j):
    dst=Path("checkpoints")/f"scale-{j}.json"
    if dst.exists():
        data=json.loads(dst.read_text())
        assert verify(data["n"],data["word"])
        print("已有样例复核",j)
        return
    n,p,h=make(j)
    P,M,a=shape(n)
    d=(M-1)//((M-1)&-(M-1))
    assert M%(p*p)==0
    print("输入",j,n.bit_length(),(p-(1 if p%4==1 else -1))//P,h,flush=True)
    stream=Random(41000+j)
    for attempt in range(1,81):
        z=stream.getrandbits(n.bit_length())
        c=Counter()
        word=generate(n,z,d,c,full=False)
        if word:break
    assert word is not None
    pp,s,t=unpack(n,word)
    assert p==pp or M%pp==0
    w=dick(t,M//pp,n)
    assert dick(w,pp,n)!=w and not dick(w,P*pp//4,n)
    out=Counter()
    assert verify(n,word,out,True)
    bad=[word[:-1],word+"0",word+"1",str(1-int(word[0]))+word[1:],
         "0"*len(word),"1"*len(word),"-"+word[1:]]
    assert all(not verify(n,x) for x in bad)
    print("新判据",attempt,pp==p,len(word),c,out,flush=True)
    f=1+P*p*((1<<(j+8))+3)
    g=1-P*p*((1<<(j+6))+5)
    m=-f*g
    assert (2*m)**10<=P**71 and shape(m)[1]%p==0
    zc=Counter()
    factors=known(m,P*p,P,zc,"主",True)
    assert f in factors or -g in factors
    assert all(m%x==0 for x in factors)
    print("主合数",m.bit_length(),zc,flush=True)
    # 两个带号因子的乘积是最坏小因子支撑内的合成辅助字段。
    l=P*((1<<(j//2))+1)-1
    r=P*((1<<(j//2))+3)+1
    badp=l*r
    assert badp**20<P**61
    zc2=Counter()
    fs=known(badp,P,P,zc2,"辅",True)
    assert fs and all(badp%x==0 for x in fs)
    mal=P*badp**2+1
    assert (2*mal)**10<=P**71
    wrong=pack(mal,badp,0)
    fail=Counter()
    assert not verify(mal,wrong,fail) and fail["辅窗"] and not fail["主乘"]
    print("辅助合数",badp.bit_length(),zc2,flush=True)
    tmp=dst.with_suffix(".tmp")
    tmp.write_text(json.dumps(dict(n=n,p=p,h=h,d=d,word=word,z=z,attempt=attempt,self=c,external=out,
                                   neg=m,factors=sorted(factors),bad=badp),ensure_ascii=False))
    tmp.replace(dst)

if __name__=="__main__":test(int(sys.argv[1]))
