"""六通道共用双位栈的半宽乘积主体。逐位弹压，帧外任意栈底不变。"""
from random import Random

WIDTH=385


def stacktest(k,pairs):
    h=k+20
    a,b=[1,0,1],[1,1,0]
    bot=a[:],b[:]
    ops=0
    # 这里把带符号输入的绝对值先按低位在顶装入。每路三条七进制轨。
    def push(stack,w):
        nonlocal ops
        for i in reversed(range(WIDTH)):
            stack.append((w>>i)&1)
        ops+=WIDTH

    def pop(stack):
        nonlocal ops
        w=0
        for i in range(WIDTH):
            w|=stack.pop()<<i
        ops+=WIDTH
        return w

    def get(w,i):
        return (w>>(3*i))&7

    for i in reversed(range(2*h)):
        w=int(i==2*h-1)<<384
        for j,(x,y) in enumerate(pairs):
            w|=(abs(x)//7**i%7)<<(9*j)
            w|=(abs(y)//7**i%7)<<(9*j+3)
        push(a,w)
    for _ in range(h):
        rem=[0]*6
        prev=[0]*6
        for i in range(2*h):
            w=pop(a)
            if not i:
                digits=[get(w,3*j+1) for j in range(6)]
            z=w&~((1<<54)-1)
            for j in range(6):
                x,y,t=[get(w,3*j+l) for l in range(3)]
                rem[j],t=divmod(t+digits[j]*x+rem[j],7)
                z|=(prev[j]+8*y+64*t)<<(9*j)
                prev[j]=x
            push(b,z)
        assert not any(rem) and not any(prev)
        prev=[0]*6
        for i in range(2*h):
            w=pop(b)
            for j in range(6):
                y=get(w,3*j+1)
                w^=(y^prev[j])<<(9*j+3)
                prev[j]=y
            push(a,w)
    ans=[0]*6
    for i in range(2*h):
        w=pop(a)
        assert w>>384==int(i==2*h-1)
        for j in range(6):
            ans[j]+=get(w,3*j+2)*7**i
    assert ans==[abs(x*y) for x,y in pairs] and bot==(a,b)
    assert ops==WIDTH*2*h*(2+4*h)
    print(k,h,ops)


if __name__=="__main__":
    rng=Random(3612)
    for k in (15,35,76):
        n=7**(k+20)-1
        stacktest(k,[(n,-n),(0,n)]+[(rng.randint(-n,n),rng.randint(-n,n)) for _ in range(4)])
