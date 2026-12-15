"""按格点直接重算两类支撑、仿射组合和连续余量。"""
from fractions import Fraction as Q

def data(a,b,length):
    pts=[(i,j) for j,l in enumerate(length) for i in range(l)]
    assert all(0<l<=r+int(b>0) for r,l in zip(length,length[1:]))
    N=len(pts)
    x=sum(i for i,j in pts)
    y=sum(j for i,j in pts)
    s=sum(max(0,a-min(i,j)) for i,j in pts) if b else 0
    t=sum(max(0,b-i if b else a-i-2*j) for i,j in pts)
    if b:w=(N*(2*a+b)-7*s-6*t,N*(a+b)-x,a*N-y,s+t)
    else:w=(N*a-3*y-6*t,N*a-x+y,y,t+y)
    return N,x,y,s,t,w
for a in (16,20):
    n,x,y,s,t,w=data(a,0,list(range(3*a,0,-3)))
    assert n*2==3*a*(a+1) and x==n*a and y*3==(a-1)*n and t*24==a*(a+2)*(2*a+5)
    print(n,x,y,t,w)
for m,l,a in [(17,22,6),(21,28,8)]:
    n,x,y,s,t,w=data(a,a,list(range(l,l+m)))
    assert n==m*l+m*(m-1)//2 and y*6==m*(m-1)*(3*l+2*m-1) and 2*x==(l-1)*n+y
    assert s*6==a*(a+1)*(3*(l+m-1)-a+1) and 2*t==m*a*(a+1)
    print(n,x,y,s,t,w)
for e,weights,shapes in [
 (Q(1,50),[33860,275332,212584],[(4,5,[*range(16,28),27,20]),(4,5,[*range(17,29),27]),
 (16,0,[49,45,41,37,33,29,24,20,16,12,8,2])]),
 (Q(1,10),[347882,741674,100950],[(20,0,[61,57,53,49,45,41,37,32,28,24,20,16,12,4]),
 (6,6,[*range(21,37),28]),(20,0,[63,59,55,50,46,42,37,33,29,24,20,16,11,3])])]:
    rows=[data(*a) for a in shapes]
    A,u,v,d=[sum(k*w for k,w in zip(col,weights)) for col in zip(*(r[-1] for r in rows))]
    assert u==v==0 and A>d*e
    print(e,rows,(A-e*d)/sum(weights))
for e in map(Q,['.1','.2','.3','.31','.32']):
    z,T,J=Q(2),Q(3,8),Q(1,2)
    B=7+e
    c=B-1
    f=2*T+J-B*T*T*(3*z+3-2*T)/(6*z)-c*J*J/(2*z)
    assert f==(203-163*e)/1024
    print(e,8*f,Q(27,2)-c*(3+e-8*f))
# 连续梯形，按横纵权系数相等选择第二个目标指数。
z,T,J=Q(2),Q(2,5),Q(23,48)
B=Q(748,100)
c=B-1
s=Q(7,5)
p=z/2+1/(24*z)-T-J
assert p==Q(1,2)+1/(12*z)-T
y=2*T+J-B*T*T*(3*z+Q(3,2)-T)/(6*z)-c*J*J/(2*z)
assert y>p*s and c*(B-4-s)<Q(27,2)
print('梯形极限',y/p,y-p*s,c*(B-4-s))
rows=[data(6,6,[*range(21,38),34]),data(21,0,[64,60,56,52,48,44,40,35,31,27,23,19,15,8]),
      data(21,0,[65,61,56,52,48,44,40,36,31,27,23,19,15,9])]
A,u,v,d=[sum(k*w for k,w in zip(col,[191685,6460,131359])) for col in zip(*(r[-1] for r in rows))]
assert u==v==0 and A>d*Q(3,25)
print('扩展',rows,(A-d*Q(3,25))/329504)
print('小乘子',2*60*288-(Q(612,100)-Q(1,4)+Q(1,1000))*60*61-Q(227*228,4))
from joint_verify import face,Matrix
from flint import fmpq as F
from pathlib import Path
for lo,hi,name,n in [(F(1,100),F(1,10),'check',96),(F(1,10),F(3,25),'extra',120)]:
    vol=0
    for g in [1,2,3]:
        a,b=face(g,lo),face(g,hi)
        for i in range(3):
            cell=a[:i+1]+b[i:]
            z=Matrix([[1,*x] for x in cell]).det()
            assert z
            vol+=abs(z)
    assert 2*vol==(F(1,2)+hi)**3-(F(1,2)+lo)**3
    out=[(int(i),int(t),Q(y)) for i,t,y in map(str.split,Path('logs/'+name).read_text().splitlines())]
    assert sorted(i for i,t,y in out)==list(range(n))
    assert min(y for i,t,y in out)>0
    print(name,vol,sum(t for i,t,y in out),[sum(t for i,t,y in out if i//24==g) for g in range(n//24)],float(min(y for i,t,y in out)))

for name,i,j in [('edge',96,144),('far',144,168)]:
    out=[(int(k),int(t),Q(y)) for k,t,y in map(str.split,Path('logs/'+name).read_text().splitlines())]
    assert sorted(k for k,t,y in out)==list(range(i,j)) and min(y for k,t,y in out)>0
    print(name,sum(t for k,t,y in out),[sum(t for k,t,y in out if k//24==g) for g in range(4,7)])
