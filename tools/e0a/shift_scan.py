"""不等宽平方，按固定字宽逐轮测试，控制位按固定槽数计算。"""
from shift_check import setup
from pathlib import Path
from plus_check import small_div
from mid_scan import budget


def test(m,k,wid=4):
    radix=1<<wid
    H,N,T=setup(2**m)
    p=4*k
    b=[(2*m*i+k-1)//k for i in range(2*p+1)]
    caps=[1<<(b[i+1]-b[i]) for i in range(p)]
    L=(2*m+wid*k-1)//(wid*k)
    J=6*(radix-1)*1458*(p+80)
    W=2*J
    if min(caps)<2*W+2:
        print('回退',m,k,b[1],W)
        return
    caps[-1]*=81
    tab=[]
    for i in range(p):
        row=[]
        for j in range(p):
            r=i+j
            s=b[i]+b[j]-b[r]
            assert s in (0,1)
            if r<p:
                row.append((j,r,729<<s))
            elif r<6*k:
                row.extend([(j,r-2*k,81<<s),(j,r-p,-9<<s)])
            else:
                row.append((j,r-6*k,-1<<s))
        tab.append(row)
    count=peak=0
    seen=set()

    def scan(y):
        nonlocal count,peak
        count+=1
        x=[(y>>b[i])%caps[i] for i in range(p)]
        assert sum(v<<e for v,e in zip(x,b))==y
        prev=[0]*p
        for h in reversed(range(L+(wid+6)//wid)):
            z=[v*radix for v in prev]
            for i,v in enumerate(x):
                digit=(v>>(wid*h))%(radix)
                if digit:
                    for j,r,c in tab[i]:
                        z[r]+=digit*c*x[j]
            carry=[]
            rem=[]
            for v,w in zip(z,caps):
                q,t=divmod(v,w)
                carry.append(q)
                rem.append(t)
            hi=max(map(abs,carry))
            peak=max(peak,hi)
            assert hi<=J+radix+9 and abs(carry[-1])<=radix+9+J//81
            for i in range(1,p):
                rem[i]+=carry[i-1]
            rem[0]-=carry[-1]
            rem[2*k]+=9*carry[-1]
            assert all(-W<=v<w+W for v,w in zip(rem,caps))
            prev=rem
        value=sum(v<<e for v,e in zip(prev,b))
        assert -N<value<2*N
        ans=[]
        for trial in (-1,0,1):
            c=out=0
            for i,(v,w) in enumerate(zip(prev,caps)):
                q=v+c+trial*(9*(i==2*k)-(i==0))
                c,digit=divmod(q,w)
                assert abs(c)<=1
                out+=digit<<b[i]
            assert out+(c-trial)*caps[-1]*(1<<b[p-1])==value-trial*N
            ans.append((c-trial,out))
        pos=max(i for i,(c,v) in enumerate(ans) if c>=0)
        assert ans[pos][0]==0
        seen.add(pos-1)
        assert ans[pos][1]==729*y*y%N
        return ans[pos][1]
    for v in [0,1,N//2,N-1,(1<<b[p])-1]:
        scan(v)
    x=small_div(5**27%N,729,N)
    for _ in range(4*m):
        x=scan(x)
    x=small_div(x,125,N)
    for _ in range(2*m):
        x=scan(x)
    cert=int(Path(f'checkpoints/X-{m}-0').read_text())
    assert 729*x%N==cert
    y=small_div(cert,729,N)
    for _ in range(2*m-3):
        x=scan(x)
    for _ in range(2*m-3):
        y=scan(y)
    assert x==y and 729*x%N==pow(T,13 if m==417 else 19,N)
    def cost(t,e):
        return 4*((4*wid*p+16)*L+1)*(64+6*p+t*(L+10+(wid+6)//wid))+2*N.bit_length()+3+e
    print('扫描',m,k,L,J,W,count,peak,seen,[cost(t,e) for t,e in
          ((6*m,0),(8*m-3,0),(2*m-3,1))],budget(m,k,8*m-3,0) if m>=4*k else None)


if __name__=='__main__':
    for m in [26,417]:
        for k in (1,2,4,8,16):
            test(m,k)
    for k in (4,8,16):
        test(417,k,16)
