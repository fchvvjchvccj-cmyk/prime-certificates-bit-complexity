"""造例结果只取 n，另做全整数复核。"""
from race_ratio import *
from pathlib import Path
from collections import Counter
from sys import argv

def bill(k):
    return k.bit_length()+k.bit_count()-2

def run(path):
    n=int(path.read_text())
    p,q,H=shape(n)
    a=H.bit_length()-1
    assert 3*n-1==2*(q+1)**2 and 3*p-2==q
    assert p*q*2+1==n and n%504==11 and n%8==3
    K=(q-1)//H
    c=p*q
    assert (c-1)&(1-c)==H*4 and (c-1)//2%H==0 and K%2==1
    # 小因子见证只用来确认 p 确实允许合成。
    l=next((i for i in range(3,100000,2) if p%i==0),None)
    b=n.bit_length()
    t=q.bit_length()
    w=pow(2,2*p,n)
    z=pow(5,K,q)
    assert pow(z,H//2,q)==q-1 and w>1 and pow(w,q,n)==1
    code=encode(n,z,w)
    stats=[]
    assert verify(n,code,stats)
    assert generator(n,2)==code
    assert not any(verify(n,u,[]) for u in ("",code+"0",code[:-1],"0"*len(code),
        encode(n,z,n-1),encode(n,z,1),encode(n,q,w),encode(n,z,n),encode(n,0,w)))
    assert signed(n,2,p,q,pow(2,p,n))
    assert (p,q) in recover(c,3)
    den=1<<b
    g=bill(K)+bill(2*p)
    v=bill(H//2)+bill(q)
    print(b,a,t,"p factor",l,"cost",g,v,g+2*v,"parts",bill(K),bill(H//2),bill(2*p),bill(q),
          "bits",b+t,"mass", (n-1-2*p)/den,"grid",dict(Counter(u[-1] for u in stats)),"steps",len(stats),flush=True)
    Path("../checkpoints/code-"+path.name).write_text(code)

if __name__=="__main__":
    for f in argv[1:]:
        run(Path("../checkpoints/n-"+f))
