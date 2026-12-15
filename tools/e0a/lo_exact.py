"""用有理端点检验对数、三次根、优化点和总常数。"""
from fractions import Fraction as Q
def log(x):
    r=(x-1)/(x+1)
    assert 0<=r<1
    a=sum(2*r**(2*i+1)/(2*i+1) for i in range(48))
    return a,a+2*r**97/97/(1-r*r)
def check():
    l,L=log(Q(2));_,T=log(Q(3))
    assert l>Q('.69314')
    s=1+Q(1,2**72)
    q=2*(1+Q(1,2**36))
    z=Q('2.001')
    assert z**3>3*s*z+q
    C=log(z)[1]/2+(Q(1,4)+Q(7,18))*T-Q('.31891')+L/6+Q(1,24*(2**72-1))
    assert C<Q('.8454')
    G=Q('.10009')
    d=G-Q(1,12)
    e=G+Q(1,6)
    assert 146*l*d>2*C and 144*L*Q('.0628')<Q('6.34')
    assert d/e>Q('.0628') and 2*C/e<Q('6.34')
    # 两种旗标，短端内点与长端截断
    for a,b in [(Q('.8354'),Q('.8355')),(Q('.5372'),Q('.5373'))]:
        if a>Q(3,4):
            assert a**8<Q(243,1024)<b**8
        else:
            assert a**4<Q(1,12)<b**4
    def rate(x,y):
        return ((2*x-1)+(y-Q(1,4)))/6-Q(1,12)
    lower=rate(Q('.8354'),Q('.5372'))
    upper=rate(Q('.8355'),Q('.5373'))
    print('成本常数、幂、截距、二重收益',*[float(x) for x in (C,d/e,2*C/e,lower,upper)])
    assert upper<Q(1,6)
if __name__=='__main__':check()
