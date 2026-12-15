"""独立复核有理端点、投影代价和每个次数的连续覆盖，不依赖生成器。"""
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict

def check(B,p,q,t,kind,box,score,key,z,j):
    a,b,c,d=box
    for u,w in [(a,c),(a,d),(b,c),(b,d)]:
        g=max(0,t-q)
        loss=0
        if kind=='simple':
            g=max(g,2+u+2*w-p*u)
            loss=2+u+2*w
        if kind=='heavy':
            g=max(g,3+2*u+2*w-p*u)
        L=min(2*(p+p*u+g),p+p*u+g+q*(B-1)-loss)
        if key=='C':
            assert 0<j<=2 and z>=j+j*j/4
            val=z*(g-q*w)-(q*u*z*z+p*w)/2+j*(1+u)*(p+q*z)-(B-1)*q*j*j/4-L*(j/2+j*j/8)
        else:
            T=F(key[1:])/100
            assert 0<T<=F(1,2) and z>T and z>=2*j>=0
            m=p+2*q-t
            v=B-5-2*u-w if kind=='one' else 1+w
            # 较大分支按最坏尺度计 x 次数项，只有不可约情形取额外增益。
            delta=1+w-v
            val=z*(g+q*(2-w)-t+(1-T)*q*delta)-q*u*z*z
            val+=m*((T-F(1,2))*v+T*(2+u)-B*T*T/2)-B*q*T
            base=F(536,100) if B==F(13,2) else F(9,2)+2*u+w
            val+=j*((1+u)*(m+2*q*z)-L-max((q-t)*base,(q-t)*(B-1)))-(B-1)*q*j*j
        assert val>=score,(val,score,box)

def verify(end,one=False):
    b,lo,hi,h,pmax=(650000,30000,101563,4,24) if end else (637000,32800,87000,2,16)
    boxes=defaultdict(list)
    bad=set()
    for line in Path('logs/table-'+str(b)+('-one' if one else '')).read_text().splitlines():
        p,q,t,kind,a,x,c,y,num,key,z,j=line.split()
        p,q,t,a,x,c,y=map(int,(p,q,t,a,x,c,y))
        assert a<=x and c<=y and a>=lo
        boxes[p,q,t,kind].append((a,x,c,y))
        if int(num)<=0:
            assert end and not one
            bad.add((p,q,t))
        check(F(b,100000),p,q,t,kind,tuple(F(i,100000) for i in (a,x,c,y)),
              F(num)/8000000000,key,F(z)/100,F(j)/100)
    expected=set()
    for p in range(1,pmax+1):
        for q in range(1,h+1):
            for t in range(2*q+1):
                modes=['base'] if end or (q==2 and t!=2) else ['one']
                if not end and q==2 and t==2:
                    modes+=['heavy']
                    if p not in (6,7):
                        modes+=['simple']
                if one:
                    modes=['one']
                for mode in modes:
                    expected.add((p,q,t,mode))
    assert set(boxes)==expected
    for group,rect in boxes.items():
        # 在所有竖边切分后的开区间上检验左极限最高点，闭包补齐边。
        cuts=sorted({lo,(hi+1)//2}|{x for r in rect for x in r[:2]})
        for a,bx in zip(cuts,cuts[1:]):
            top=0
            for c,y in sorted((c,y) for l,r,c,y in rect if l<=a and r>=bx):
                if c<=top:
                    top=max(top,y)
            assert top>=hi-2*a,(group,a,bx,top)
    print(b,len(expected),sum(map(len,boxes.values())),len(bad),'逐行与覆盖交叉复核通过')
    if end:
        print('未封闭次数分组',*[sum(y==q for x,y,z in bad) for q in range(1,5)])
if __name__=='__main__':
    verify(False)
    verify(True)
    verify(True,True)
