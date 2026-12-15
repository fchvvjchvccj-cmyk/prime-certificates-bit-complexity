"""弱规范同帧连续乘法。各乘积对角线按六种倍率拆开作整数卷积。"""
from pathlib import Path
from math import prod
from shift_check import setup
from flint import fmpz_poly

def scan(m,r,k,w):
    H,N,T=setup(2**m*3**r)
    p=4*k
    R=2**w
    a,c=2*m//k,(2*r+1)//k
    base=2**a*3**c
    weights=[2**((2*m*i+k-1)//k)*3**(((2*r+1)*i+k-1)//k) for i in range(2*p)]
    B=[weights[i+1]//weights[i] for i in range(p)]
    assert all(weights[i+k]==H*weights[i] for i in range(2*p-k))
    assert prod(B)==H**4
    W=56*p*R
    if base<2*W+2:
        print('窄槽',m,r,k,w)
        return
    rad=[2**min(w,a-i) for i in range(0,a,w)]
    v=1
    while 3**(v+1)<=R:v+=1
    rad.extend(3**min(v,c-i) for i in range(0,c,v))
    L=len(rad)
    # 纯二部把顶字并入最高乘数。允许一个额外符号位。
    if not r:
        rad=[R]
        while 2*prod(rad)<6*base+W:
            rad.append(R)
    # 混合族的顶字放控制。整轮对角线的张量由小整倍率分解。
    def digits(i):
        return (2*m*i+k-1)//k-a*i,((2*r+1)*i+k-1)//k-c*i
    # 用公共等比缩放仅作为软件计算卷积的加速，逐对验证实际张量。
    scale=[2**u*3**v for u,v in map(digits,range(2*p))]
    assert all(scale[i]*scale[j]*weights[i+j]==weights[i]*weights[j]*scale[i+j]
               and scale[i]*scale[j]//scale[i+j] in (1,2,3,6)
               for i in range(p) for j in range(p))
    peak=fix=counter=0
    def pack(x):
        return [x//u%b for u,b in zip(weights,B)],[0]*p
    def value(x):
        return sum((a+b)*u for a,b,u in zip(*x,weights))
    def mul(left,right):
        nonlocal peak,fix,counter
        counter+=1
        op=fmpz_poly([(a+b)*s for a,b,s in zip(*left,scale)])
        acc=[0]*p
        y,z=map(list,right)
        rows=[]
        for d in (rad if r else rad[:-1]):
            rows.append([a%d+(1 if b>=0 else -1)*(abs(b)%d) for a,b in zip(y,z)])
            y=[a//d for a in y]
            z=[(1 if a>=0 else -1)*(abs(a)//d) for a in z]
        assert (not r or (not any(z) and max(y)<6))
        rows.append([a+b for a,b in zip(y,z)])
        for digit,d in zip(rows[::-1],[1]+(rad if r else rad[:-1])[::-1]):
            assert max(map(abs,digit))<2*R
            conv=op*fmpz_poly([b*s for b,s in zip(digit,scale)])
            raw=[int(conv[i])//scale[i] for i in range(2*p)]
            for i in range(p,6*k):
                raw[i-2*k]+=raw[i]
                raw[i-p]-=raw[i]
            for i in range(6*k,2*p):
                raw[i-6*k]-=raw[i]
            parts=[divmod(a*d+b,cap) for a,b,cap in zip(acc,raw,B)]
            q,rem=map(list,zip(*parts))
            peak=max(peak,max(map(abs,q)))
            corr=[-q[-1]]+q[:-1]
            corr[2*k]+=q[-1]
            fix=max(fix,max(map(abs,corr)))
            assert fix<=W
            acc=[a+b for a,b in zip(rem,corr)]
        out=rem,corr
        v=value(out)
        assert -N<v<2*N and (v-value(left)*value(right))%N==0
        return out
    def lift(x,n):
        for _ in range(n*m):
            x=mul(x,x)
        for _ in range(n*r):
            x=mul(mul(x,x),x)
        return x
    x=lift(pack(pow(5,27,N)),4)
    mid=value(x)%N
    x=lift(pack((mid+((-mid*pow(N,-1,125))%125)*N)//125),2)
    cert=int(Path(f'../shift/checkpoints/X-{m}-{r}').read_text())
    assert value(x)%N==cert
    for y in (x,pack(cert),pack(N-1),pack(0),pack(1)):
        start=value(y)%N
        for _ in range(2*m-3):
            y=mul(y,y)
        for _ in range(2*r):
            y=mul(mul(y,y),y)
        assert value(y)%N==pow(start,H//24,N)
        if start==cert:assert value(y)-pow(T,[0,7,13,1,19][2**m*3**r%5],N) in (-N,0,N)
    if r:
        print('混合',m,r,k,w,B,peak,fix,counter)
        return
    def bill(l):
        sweeps=96+8*p+l*L
        return sweeps,4*((4*w*p+16)*L+1)*sweeps+2*N.bit_length()+4
    print('扫描',k,w,p,L,a,sorted({(b,B.count(b)) for b in B}),peak,fix,counter,
          bill(6*m),bill(8*m-3),bill(2*m-3),128*p*(w+(W+1).bit_length()+12)+2048)
if __name__=='__main__':
    scan(83,4,2,4)
    for k,w in [(27,16),(18,16),(16,16),(16,4),(36,4),(20,16)]:
        scan(417,0,k,w)
