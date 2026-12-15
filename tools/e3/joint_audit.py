"""完整性和尺寸检查。构造答案只在独立恢复之后比较。"""
from pathlib import Path
from fractions import Fraction as Q
from math import prod
from joint_data import data
from joint_probe import ctx
from lift_grid import read,digits
import json
def get(name):
    return json.loads(Path('checkpoints',name+'.json').read_text())
def check():
    n0=int(Path('checkpoints/0.n').read_text())
    r0=get('recovered')
    a=get('component-0-62-10-1-3')
    A=ctx.from_dict({tuple(i):v for i,v in a['relation']})
    assert a['pullback']==[2,[4,2],[[[4,2],1]]]
    stamps=[]
    for i,(n,j,k,l,r,s) in enumerate(data()):
        assert int(Path('checkpoints',str(i)+'.n').read_text())==n
        P,C,t=read(n)
        e=1+P*k
        d=get('carry'+str(i))
        assert d['found']==[k,l,r,s,1+P*e*r,1+P*e*s]
        assert prod(d['found'][-2:])==n and not all(d['old'])
        assert k**10>=P**3 and k*k*l<=P*(1<<(j//64)) and r*r>=P
        assert (2*n)**2<=P**13 and t==k+e*l+e*e*r*s
        assert digits(P,t)[0]-d['h']*P==k+l-r*(r-1)
        if i==0:
            assert n0==n and not A(k,l) and r0['found']==[[k,*d['found'][-2:]]]
            print('因子短式',k,r,s.bit_length(),j,n.bit_length(),a['heights'][0].bit_length())
        stamps.append(d)
    print('旧单项命中',[(i,d['old']) for i,d in enumerate(stamps) if any(d['old'])])
    print('合计',len(stamps),max(d['rss'] for d in stamps),sum(d['elapsed'] for d in stamps),
          max(d['count'] for d in stamps),sum(0 in d['front'] for d in stamps))
def dims():
    for d,h,a in [(24,4,8),(30,1,8)]:
        dims=[(i,l) for i in range(d+1) for l in range(h+1)]
        print('三角',len(dims),sum(max(0,a-i-min(i,l)) for i,l in dims),sum(i for i,l in dims),sum(l for i,l in dims))
    D=240
    G=2*56*D-(Q(11,2)-Q(3,10)+Q(1,200))*56*57-Q(3,10)*183*184
    assert 192*G> D*10+239*D//2
    print('小区余量',192*G-D*10-239*D//2)
    print('一阶余量',8*Q(136,100)-Q(261,50)*65/62-15*Q(36,100))
    # 线性曲线上的两个不同投影，最坏节点逐项核对。
    z=Q(7,4)
    t=Q(8,25)
    B=Q(311,50)
    lim=[]
    for u,v in [(Q(3,10),Q(1,2)),(Q(3,10),Q(62,100)),(Q(36,100),Q(1,2))]:
        for m in range(1,33):
            w=2-v if m>=3 else 3-v
            lim.append(z*w-u*z*z-m*v/2+t*((2+u+v)*(m+2*z)-B*(1+z))-B*m*t*t/2)
    print('非分裂最小余量',min(lim))
    assert min(lim)>Q(1,5)
    S=Q(3,2)
    split=min((1+u/2-B/8)+S*(1+u/2-Q(112,200))-u*S*S/2-B/8 for u in [Q(3,10),Q(36,100)])
    print('分裂最小余量',split)
    assert split>0
if __name__=='__main__':
    dims()
    check()
