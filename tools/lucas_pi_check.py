"""补充核验方向递推、两种字符覆盖的误差界和物理逐趟对照。"""
from lucas_pi import Gate, run, ref, oracle
from race_gauss_fixed import times, square, red, scale, step, add

def sig(x,n):
    a,b,c = x
    return red((a-2*b+3*c,-c,b-c),n)

def homogeneous(v,n,op):
    # 对节点方向执行一轮，不在中间求逆。
    y = sig(v,n)
    z = sig(y,n)
    if op=="square":
        return square(times(v,step(v,add(y,z),n),n),n)
    if op=="star":
        y,z = z,y
    mul = lambda x,t:times(x,t,n)
    h = mul(v,mul(y,z))[0]
    tr = lambda x:3*x[0]-x[1]+5*x[2]
    q = (2*tr(square(v,n))-tr(v)**2)%n
    a = add(add(scale(6,v),scale(3,y)),scale(-2,z))
    b = mul(v,add(add(scale(2,v),scale(4,y)),scale(-1,z)))
    c = mul(square(v,n),y)
    return red(add(add(scale(h*h,a),scale(h*q,b)),scale(q*q,c)),n)


def direction():
    count = drop = 0
    for n in (13,41,55,97,125,197):
        for i in range(n):
            g = Gate(n)
            v = g.read((i,(i+1)%n,(i**2+2)%n))
            try:
                x = g.lift(v)
            except ValueError:
                continue
            for op,image in (("square",g.dbl(x)),("pi",g.pi(x)),("star",g.pi(x,True))):
                w = homogeneous(g.raw(v),n,op)
                try:
                    y = g.lift(g.read(w))
                except ValueError:
                    drop += 1
                    continue
                assert g.raw(y)==g.raw(image)
                count += 1
    print("direction",count,drop,flush=True)


def seed_check():
    # 三个非平凡二次特征分别对应相邻两个分母的积。
    for p in (13,41,97,293,503):
        if not ref.prime(p):
            continue
        r = next(i for i in range(p) if (i**3+i*i-2*i-1)%p==0)
        t = [r,(r*r-2)%p,(1-r-r*r)%p]
        total = 1
        joint = 0
        q = [1]*3
        mixed = [7]*3
        for z in range(p):
            _,ok,sg = oracle(p,z)
            total += int(not ok)
            joint += int(ok and sg)
            d = [(z*z-x*z+1)%p for x in t]
            h = [pow(d[i]*d[i-1],(p-1)//2,p)==1 for i in range(3)]
            assert sg==(not all(h))
            for i in range(3):
                q[i] += h[i]
                mixed[i] += 7*(h[i] and not ok)
        N = p+1
        assert all((2*a-N)**2<=4*p for a in q)
        assert all((2*a-N)**2<=2500*p for a in mixed)
        assert 4*joint==6*(N-total)-2*(sum(q)-sum(mixed)//7)
        print("cover",p,total-1,joint,flush=True)


def core(b,stat):
    # 每个普通节点统一给两趟。乘法启动两趟，每位两趟，逆另付六趟每次半差。
    _,S,M,_,_,half,peak,ops = stat
    trips = 2*ops+2*b*(S+M)+6*half
    height = 97*(b+2)
    assert peak<=32
    return trips,2*height*trips,4*height*trips


def finite():
    # 不调用射影程序，直接在六次分圆环核验小素数的统一概率保底。
    worst = (1,1)
    for p in range(13,577,14):
        if not ref.prime(p):
            continue
        good = sum(all(oracle(p,z)[1:]) for z in range(p))
        assert 7*good>=p
        if worst[0]*p>good*worst[1]:
            worst = good,p
    print("least",worst,flush=True)


def extra():
    n = 2*7**80-1
    b = n.bit_length()
    for mode in "ABCD":
        c,h,t = run(n,mode,2)
        v = run(n,mode,cert=c)[2]
        print("core",mode,core(b,h),core(b,t),core(b,v),flush=True)
    # 一个合法种子在原射影图册上失效，但在新初始化中成功。
    for n in range(13,400,14):
        if not ref.prime(n):
            continue
        for z in range(n):
            g = Gate(n)
            x = g.sample(z)
            if g.v[g.norm(g.minus(x,g.scalar(g.two)))]==0 and run(n,"B",z)[0]:
                print("lost",n,z)
                return
    raise AssertionError("未遇到退化样本")


if __name__=="__main__":
    direction()
    seed_check()
    extra()
    finite()
