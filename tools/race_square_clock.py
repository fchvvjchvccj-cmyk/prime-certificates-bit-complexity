"""规范字段与逐位乘法退路，未计入的控制流程单列于报告。"""
from race_square_meter import *
from race_ratio_clock import column

def pack(n,s,h,kind,ix,x,project):
    b=n.bit_length()
    return (str(int(s<0))+str(int(kind=='tr'))+str(int(project))+format(len(ix)-2,'02b')+
            format(h,f'0{b.bit_length()}b')+''.join(format(i,'03b') for i in ix)+
            format(x,f'0{b if project else 7}b'))

def read(n,bits):
    b=n.bit_length()
    w=b.bit_length()
    if len(bits)<5+w or len(bits)>5+w+12+max(7,b) or set(bits)-{'0','1'}:return False
    s=1-2*int(bits[0])
    kind,a=('tr',5) if bits[1]=='1' else ('pow',3)
    project=bits[2]=='1'
    k=int(bits[3:5],2)+2
    h=int(bits[5:5+w],2)
    off=5+w+3*k
    if k>4 or len(bits)!=off+(b if project else 7):return False
    ix=tuple(int(bits[i:i+3],2) for i in range(5+w,off,3))
    return blind(n,s,h,kind,a,ix,int(bits[off:],2),project)

def run():
    for i,n,s,h,kind,a,ix in cases():
        ds,_=plan(n,s,h,kind,a,ix)
        b=n.bit_length()
        z=next(x for x in range(2,128) if blind(n,s,h,kind,a,ix,x,False))
        seed=(pow if s==1 else trace)(z,(n-s)//prod(ds),n)
        L=pack(n,s,h,kind,ix,seed,True)
        l=pack(n,s,h,kind,ix,z,False)
        for w in L,l:
            assert read(n,w) and not read(n,w[:-1]) and not read(n,w+'0')
        assert not read(n,pack(n,s,h,kind,ix,n,True))
        aux,pr,t,*_=rates(n,s,h,kind,ix,ds)
        tau=128*b+2
        nfield=5+len(ix)
        # 每个字段一次，首停和尾探各一次。主指数、标志、控制转移另计。
        def part(w):return 97*b+2+nfield*tau+len(w)+2
        print(i,len(l),len(L),part(L),tau,(aux+t)*(b+2)*tau)
        if i in (0,1):
            x,y=seed,seed
            z=0
            for _ in range(b):x,y,z=column(n,x,y,z,b)
            assert z==seed*seed%n
        if kind=='tr':print("T7",i,extract(n,s,h,kind,7,max(ix)+1))
if __name__=='__main__':run()
