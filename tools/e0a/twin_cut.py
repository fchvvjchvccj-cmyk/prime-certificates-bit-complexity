"""常数寄存器的分段短迹。复核每段只读起点及公开运算表，按原链逐乘积收费。"""
from math import gcd, isqrt
from twin_race import source, base
from recover_trace import D
from sys import argv
import json


def plan(m,f):
    three = five = 0
    while m%3==0:
        m //= 3
        three += 1
    while m%5==0:
        m //= 5
        five += 1
    ops = 's'*(f.bit_length()-3)
    if m>1:
        w = (isqrt(5*m*m)-m)//2
        d,e = m-w,2*w-m
        ops += 'i'
        while d!=e:
            if d<e:
                d,e = e,d
                ops += 'x'
            if d<=4*e:
                d -= e
                ops += 'a'
            elif d%2==0:
                d //= 2
                ops += 'l'
            elif e%2:
                d = (d-e)//2
                ops += 't'
            else:
                e //= 2
                ops += 'r'
        ops += 'e'
        if d>1:
            ops += 'b'+bin(d)[3:-1]+'z'
    return ops+'3'*three+'5'*five


def step(s,ch,n):
    a,b,c = s
    if ch=='x':
        return b,a,c
    triple = {
        's':lambda:(a*a-2,0,0),
        'i':lambda:(a*a-2,a,a),
        'a':lambda:(a,a*b-c,b),
        'l':lambda:(a*a-2,b,a*c-b),
        't':lambda:(a*a-2,a*b-c,c),
        'r':lambda:(a,b*b-2,b*c-a),
        'e':lambda:(a*b-c,0,0),
        'b':lambda:(a,a*a-2,a),
        '0':lambda:(a*a-2,a*b-c,c),
        '1':lambda:(a*b-c,b*b-2,c),
        'z':lambda:(a*b-c,0,0),
        '3':lambda:(a*((a*a-3)%n),0,0),
        '5':lambda:quint(a,n),
    }[ch]()
    return tuple(x%n for x in triple)


def quint(a,n):
    y = a*a%n
    return a*((y*(y-5)+5)%n),0,0


def segments(m,f,w):
    seg = []
    v = 0
    code = ''
    for ch in plan(m,f):
        c = 0 if ch=='x' else (3 if ch=='5' else (2 if ch in 'ltr013' else 1))
        if c+v>w:
            seg.append((code,v))
            code,v = '',0
        code += ch
        v += c
    return seg+[(code,v)]


def run(n,start,code):
    for ch in code:
        start = step(start,ch,n)
    return start


def verify(n,x,f,m,w,states):
    blocks = segments(m,f,w)
    if len(states)+1!=len(blocks) or any(len(st)!=3 or any(t<0 or t>=n for t in st) for st in states):
        return False
    starts = [(x,0,0)]+states
    ends = [run(n,s,op) for s,(op,_) in zip(starts,blocks)]
    return ends[:-1]==states and ends[-1][0]==-D(x,f//4,n)%n and gcd(D(x,f//4,n),n)==1


def cuts_aux(r,z,p,w):
    H = p
    while H**10<r**3:
        H *= p
    assert (r-1)%H==0 and 0<z<r
    block = w//(p-1)
    assert block>=1
    # 三部末端另留一次平方，最后判定可另行核对。
    times = 0
    while H>p:
        H //= p
        times += 1
    steps = [min(block,times-i) for i in range(0,times,block)]
    states = [z]
    for a in steps:
        states.append(pow(states[-1],p**a,r))
    def verify_aux(data):
        if len(data)!=len(steps) or data[0]!=z or any(not 0<=x<r for x in data):
            return False
        ends = [pow(x,p**a,r) for x,a in zip(data,steps)]
        v = ends[-1]
        return ends[:-1]==data[1:] and (v==r-1 if p==2 else (v*v+v+1)%r==0)
    assert verify_aux(states[:-1])
    assert not verify_aux(states[:-2]+[(states[-2]+1)%r])
    return (len(steps)-1)*r.bit_length(),max(steps)*(p-1)+(p==3)


def check(l):
    n,F,r = source(l)
    # f 取许可错误方向证明的最小二部，H 是被生成端投影消去的倍数。
    f = 4
    while (r-1)%(2*(F//f)) or r<4*(F//f):
        f *= 2
    H = F//f
    assert F>=f and 2*H <= r-1 and (r-1)%(2*H)==0
    (_, z),(u,old) = json.loads((base/f'proof-{l}.json').read_text())
    t = (-u*u-2)%n
    m,S = 2*r-1,4*r-3
    x = D(t,H*S,n)
    assert x==D(old[-1][1],H,n)
    # 单独保留 A，避免验证时重复 D_(f/4)。切段以 A 为起点。
    A = D(x,f//4,n)
    assert (D(A,m,n)+A)%n==0 and gcd(A,n)==1
    assert A==D(D(t,F//4,n),S,n)
    assert r>=F and f<=F and n+1==F*r*S
    g = n.bit_length()
    for w in (isqrt(g)+1,8):
        blocks = segments(m,4,w)
        states = []
        s = (A,0,0)
        for op,_ in blocks:
            s = run(n,s,op)
            states.append(s)
        states.pop()
        assert verify(n,A,4,m,w,states)
        fake = states.copy()
        fake[0] = ((fake[0][0]+1)%n,)+fake[0][1:]
        assert not verify(n,A,4,m,w,fake)
        count = sum(c for _,c in blocks)
        assert count+F.bit_length()-3==old[-1][3]
        fee,dep = cuts_aux(r,z,3 if l==962 else 2,w)
        extra = 3*g*len(states)+fee
        wire = r.bit_length()+g+extra
        assert wire<=8*(3+g*(6*(g+2)+20))
        print('cut',l,f.bit_length()-1,'projection',old[-1][2]+H.bit_length()-1,
              'verify',count+f.bit_length()-3,'width',w,'depth upper',w+f.bit_length()-3,
              'segments',len(blocks),'aux',fee,dep,'wire',wire,flush=True)


if __name__=='__main__':
    for k in argv[1:]:
        check(int(k))
