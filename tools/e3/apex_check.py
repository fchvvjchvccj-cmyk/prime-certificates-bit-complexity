"""换根表独立校验器。用原公式和有理数重建每个顶点，验证叶路径组成完整二叉树。"""
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
from itertools import product

def corners(word):
    a,b,c=(F(3,10),F(0)),(F(3,10),F(1,2)),(F(11,20),F(0))
    h,j=F(651,100),F(33,5)
    for depth,s in enumerate(word):
        if depth%3==2:
            if s=='0':
                j=(h+j)/2
            else:
                h=(h+j)/2
        else:
            _,x,y,z=max(((p[0]-q[0])**2+(p[1]-q[1])**2,p,q,r)
                        for p,q,r in [(a,b,c),(b,c,a),(c,a,b)])
            mid=tuple((e+f)/2 for e,f in zip(x,y))
            a,b,c=(x,mid,z) if s=='0' else (mid,y,z)
    return product((a,b,c),(h,j))

def cost(code,key,z,T,J,u,w,B):
    q,k,i,l,d=code
    c=B-1
    small=B-5-2*u-w
    big=1+w
    diff=d*(1+u)+q*(2+u+big)-k*B
    A=((i+l)*u+q*(small+2)-diff)/2
    D=A+diff
    left=i+A-((i+q+d-l+1)//2)*min(1,small)
    right=l+D-((l+q-d-i+1)//2)*min(1,big)
    if key>=2:
        m,v,H,weight=l,big,D,q-k
        E=left+d*c if key%2 else right
    else:
        m,v,H,weight=i,small,A,k
        E=right-d*c if key%2 else left
    g=z*(H-m*u-q*v)-(q*u*z*z+m*v)/2
    g+=T*(2+u+v)*(m+q*z)-B*(m+q)*T*T/2-weight*B*((1+z)*T-T*T)
    g+=J*(1+u)*(m+q*z)-c*q*J*J/2-J*E
    return g

def check():
    want=set()
    for q in range(1,5):
        for i in range(1,26+2*q):
            want.add((2*q,q,i,i,0))
            for l in range(1,26+2*q-i):
                for k,d in product(range(q+1),range(-q,q+1)):
                    if -q<=l-i-d<=q:
                        want.add((q,k,i,l,d))
    got=defaultdict(set)
    low=1
    count=0
    for line in Path('logs/apex-grid').read_text().splitlines():
        r=line.split()
        code=tuple(map(int,r[:5]))
        assert r[5][0]=='r'
        word=r[5][1:]
        assert len(word)<=6 and set(word)<=set('01')
        assert word not in got[code]
        got[code].add(word)
        key=int(r[7])
        z,T,J=[F(i)/100 for i in r[8:]]
        assert 0<T<min(z,1) and 0<=J<z and 0<=key<4
        g=min(cost(code,key,z,T,J,u,w,B)for (u,w),B in corners(word))
        assert g==F(r[6])/30720000000 and g>F(1,500)
        low=min(low,g)
        count+=1
    assert want==set(got)
    for words in got.values():
        for x in range(64):
            assert sum(format(x,'06b').startswith(w) for w in words)==1
    print('换根全表通过',len(want),count,count*6,low)

if __name__=='__main__':
    check()
