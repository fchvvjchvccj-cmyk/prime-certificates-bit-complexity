"""先盲验，再对照旧自动算法和实际阶。只在云端运行。"""
from race_interval import *
from pathlib import Path
from race_square_auto import produce
from time import process_time_ns
from flint import fmpz

def sq(a):return a.bit_length()-1
def mul(a):return a.bit_count()-1
def price(a):return sq(a)+mul(a)
def samples():
    for h in (8,16,25,40,60,82):
        n=int(Path(f"../checkpoints/n{h}").read_text())
        b=n.bit_length()
        t=process_time_ns()
        cert,i=make(n)
        u=process_time_ns()
        assert read(n,cert)
        v=process_time_ns()
        assert not any(read(n,z) for z in ('',cert[:-1],cert+'0','0'+'0'*b,'0'+'1'*b))
        A,B,j,e=front(n)
        assert j==h
        H,w,_,R=params(h)
        K=R*(H//2)
        P=(n-1)//(A*B)
        attempts=(2,3,5,7).index(i)+1
        c=price(B)+2*price(A)+1
        gen=sq(K)+1+attempts*(sq(P)+c)
        ext=sq(K)+1+c
        raw=sq(K)+1+2*sum(price(a) for a in (n-1,(n-1)//A,(n-1)//B))+2
        _,l,r=band(n,A,1)
        sig='1'+format(i,f'0{b}b')*2
        assert read(n,sig)
        print('blind',b,A.bit_length(),B.bit_length(),e[1],r-l+1,i,gen,ext,raw,
              'layers',sq(K)+1,sq(P),sq(A),sq(B),'short',mul(K),mul(P),
              'us',(u-t)//1000,(v-u)//1000,'r30',produce(n),flush=True)
        yield n,A,B,int(cert[1:],2),H

if __name__=='__main__':
    data=list(samples())
    for n,A,B,x,H in data:
        p,q=[1+i*H for i in range(1,8*(H.bit_length()-1)+2,2) if B%(1+i*H)==0]
        assert p*q==B and 1<p<q
        assert gate(n,A,B,pow(x,p,n)) and (A*q)**2<n
        assert pow(x,A*q,n)!=1
        print('post',n.bit_length(),(p-1)//H,(q-1)//H,(A*q)**2<n,gate(n,A,B,pow(x,p,n)))
    n,A,B,x,H=data[0]
    for N in (n-1,n+1):
        print('post80',N, fmpz(N).factor())
