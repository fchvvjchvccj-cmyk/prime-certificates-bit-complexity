"""第 40 轮，闭包搜索和与搜索分离的整数复核。"""
from fractions import Fraction as F
import sys

# b 为零时用直接曲线，其余用两个局部条件的交。
SUPPORTS=[
    (17,0,[54,53,53,52,52,51,51,50,49,49,48,48,42]),
    (16,0,[49,48,48,48,47,47,46,46,45,45,44,44,43,41]),
    (7,8,list(range(27,45))+[34])]
MULT=[195414,1891746,4619904]

def best(a,b,u,v,imax=78,jmax=36):
    # 下标为行长，权重统一放大一万倍。首行不设前驱要求。
    prev=[(0,0,())]*(imax+2)
    res=(0,0,())
    for j in range(jmax+1):
        for i in range(imax,-1,-1):
            prev[i]=max(prev[i],prev[i+1])
        val,size,path=prev[0]
        now=[(val,size,path+(0,))]
        gain=0
        for i in range(imax+1):
            m=min(i,j)
            if b:
                gain+=a*(20000+u+v)+b*(10000+u)-i*u-j*v-70000*max(a-m,0)-60000*max(b-i,0)
            else:
                gain+=a*(10000+u)-i*u-j*(20000-2*u-v)-60000*max(a-i-m,0)
            val,size,path=prev[i if b else i+1]
            now.append((val+gain,size-i-1,path+(i+1,)))
        prev=now
        for val,size,path in now[1:]:
            if val>0 and (not res[0] or size>res[1]):
                res=(val,size,path)
    return res

def verify():
    combo=[0]*3
    for w,(a,b,path) in zip(MULT,SUPPORTS):
        pts={(i,j) for j,n in enumerate(path) for i in range(n)}
        # 直接按移位展开的全部可能次数检查闭包。
        for i,j in pts:
            for h in range(min(i,j)+1):
                assert all((k,j-h) in pts for k in range(i-h+1))
                if not b:
                    assert all((k,j-h) in pts for k in range(i+1))
        n=len(pts)
        x=sum(i for i,j in pts)
        y=sum(j for i,j in pts)
        s=sum(max(a-min(i,j),0) for i,j in pts) if b else 0
        t=sum(max(b-i if b else a-i-min(i,j),0) for i,j in pts)
        if b:
            row=(n*(2*a+b)-7*s-6*t,n*(a+b)-x,n*a-y)
            loss=s+t
        else:
            row=(n*a-6*t-2*y,n*a-x+2*y,y)
            loss=t+y
        print(n,x,y,s,t,row,loss)
        assert loss<=6500 and n<=673
        for i in range(3):
            combo[i]+=w*row[i]
    assert combo[1:]==[0,0] and F(combo[0],sum(MULT))==F(987299,558922)
    print("组合",combo,F(combo[0],sum(MULT))-F(6500,30000))
    for a,b,u,v in [(9,12,6,4),(4,6,5,2),(18,26,8,4),(39,34,6,8)]:
        shifts={(i,j) for i in range(a) for j in range(b)}
        cells={(i+k,j+l) for i,j in shifts for k in range(4) for l in range(4)
               if k<3 or l<=1}
        left=cells-{(i+2,j+3) for i,j in shifts}
        d=len(left)
        x=sum(i for i,j in left)
        y=sum(j for i,j in left)
        gain=32*a*b-u*x-v*y
        need=16*(x+y)+4*d*(d-1+2*len(cells).bit_length())
        assert gain*128>need
        print("投影",u,v,len(cells),d,x,y,gain,need)
    for a,num in [(5,44),(6,6),(8,4),(10,3)]:
        d=2*a+1
        margin=a*d-F(180001,30000)*sum(max(a-2*i,0) for i in range(d))-F(151,100*num)*a*(a+1)/2
        assert margin*128>d*(F(d-1,4)+1+F(d.bit_length(),2)+F(1,50))
        print("零进位",d,num,margin)

if __name__=="__main__":
    verify()
    if "search" in sys.argv:
        for (a,b,path),(u,v) in zip(SUPPORTS,[(4659,8044),(4929,7800),(4935,7791)]):
            print(a,b,best(a,b,u,v))
