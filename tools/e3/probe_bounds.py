"""严格有理数参数表。包含有限常数、旧支撑缩减及极限压力见证。"""
from fractions import Fraction as F
from itertools import combinations

def gap(c,s,H,a,m):
    return s*a-(c+H/m)*a*(a+1)/(2*(2*a+1))

def first(c,s,H,a,m,tight=False):
    g=gap(c,s,H,a,m)
    if g<=0:return 10**12
    rhs=(F(a,64) if tight else a)+1+F(a,2)+F((2*a+1).bit_length(),2)
    return max(8,int(rhs/g)+1)

def charts():
    for cp in [710,725,750,775,790]:
        C=F(cp,100)
        for s,c in [(1,(C-1)/2),(2,C)]:
            H=c/2-s+F(1,100)
            found=[]
            for a in range(1,161):
                lo,hi=0,400
                while hi-lo>1:
                    m=(lo+hi)//2
                    if first(c,s,H,a,m)<=128:hi=m
                    else:lo=m
                if hi<400:
                    found.append((2*a+1,hi,first(c,s,H,a,hi)))
            z=min(found,key=lambda r:r[0]**3*r[1])
            if cp==710:
                a,m=(2,3) if s==1 else (6,6)
                H=F(54 if s==1 else 156,100)
                print("题设",s,gap(c,s,H,a,m),first(c,s,H,a,m),first(c,s,H,a,m,True))
            print(cp,s,"窄维",min(found),"折中",z)
    # 以列指数为整数的窗口，取整误差只付在最宽的一格。
    for a,s,c,H in [(2,1,F(305,100),F(525,1000)),(6,2,F(71,10),F(155,100))]:
        for m in range(1,8):
            d=2*a+1
            vol=gap(c,s,H,a,m)
            cost=F(a,64)+F(a,2)+F(d.bit_length(),2)+F(a*(a+1),2*d)
            if vol>0:print("整位窗",d,m,max(8,int(cost/vol)+1))

if __name__=="__main__":charts()
