"""判据使用的固定常量表。三坐标按 1、T、T² 顺序，末项为公共正分母。"""

from math import isqrt

Y0 = {
    (29,29): (
        6666030397043498805119752239859194800653627551573030088950898794,
        267100490677531019405553125643729645483157293001601015022331276276,
        495588894574329497667108948382728868110463565906940841210552876801,
        642554405346449353654084490059204551183696882546282250934599990349),
    (29,43): (
        373064721373185941136986081661092853843414480354359460603262908263226078,
        770322141637157034254374454605733081248441661530303609944956605583331940,
        -61894982538968079826927312136007648508306998899406023811402420768785463,
        624274972615942464275602878683140622832681146742856164715804666864133707),
    (29,71): (
        -59075281343878042851705731001377693355811307183361748509221082690396846640018758,
        -8964047762442869380909001418698525332027544818845745701338566795352069123582332,
        13733467694422787722727704973430860275269877289063926489440539376408050113948457,
        26183167508045186392621245010605346762917196704650312928342431419566426092743151),
    (43,29): (
        -75276992679169450275808074370104635082461535766503809272130177097702,
        -16337620960411065041029485632165799392156023068406629594941914398996,
        19315327136626537248075939200027082919286285283715624836870511613753,
        33007640628224572423211005011241573846653298483300535665286575872701),
    (43,43): (
        58091964587925514246108141347887420858327578633189417419521902727026946966,
        -28922989801828798060545737128803647407515309647463242096220322043860501940,
        -43732557378629683455628505896255116952675593658588441378560239704396907423,
        32068636955638964644302091603013447460711607634633358021240791550942692443),
    (43,71): (
        552004231627277466310283583956414208973147004998721793284006017530866802284388666,
        87712787687138011158000515192253755818511611618942300678024140700156720270692348,
        503917231870367387090226920112357290304082137502905008917465749707834829782677705,
        1345013864076120752362727075960707607640670098858908300726421570804253858510468799),
    (71,29): (
        -10355431653286902388363571653275767667919143262173279143859186736685694,
        1222414875456368783250699843175944263008007682120788454259708491831868,
        5985476113012230485885842008415727355092229512780858647583331860266537,
        4971797294211197621467432257367395168254420761082577551744594522959349),
    (71,43): (
        9485658299044585108393890322097533665180089865598595278624586241994011019422,
        -3106148093266733074651318150301160751845065024096438329861135767436975676420,
        -7186129310629319036525564063738560253531062739620435251326192317154167908975,
        4830359256539899360207475807601879265586012934964812996695546996316606500707),
    (71,71): (
        -58753022065933017120948410971022981071762525705748289058083738466306332055145439198,
        126694513194170293582265116925202447518820976922684157169362927621241277386607252300,
        131206757524183135512894472869460143383041309467384772905479674154380465992260202425,
        202593586297473420339433781854835798243386530068019028624983093558347936097633274151)
}

def read(i,j,n):
    """每坐标一次固定分母整除。小输入可先对分子取余。"""
    a,b,c,h = Y0[i,j]
    if n<=1 or not n%i or not n%j:
        raise ValueError("分母不合法")
    def lift(x):
        x %= n
        r = (-x*pow(n,-1,h))%h
        return (x+r*n)//h
    return lift(a),lift(b),lift(c)

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def scale(c,a):
    return tuple(c*x for x in a)

def red(a,p):
    return tuple(x%p for x in a) if p else a

def square(t,n):
    a,b,c = t
    p,q,r,s = c*c,b*(a+2*c),a*(a-b),(a+b-2*c)*(b+2*c)
    return red((r+q-p,2*q-p,s-q+7*p),n)

def times(x,y,n):
    a,b,c = x
    d,e,f = y
    u,v,w = a*d,b*e,c*f
    r = (a+b)*(d+e)-u-v
    s = (a+c)*(d+f)-u-w
    t = (b+c)*(e+f)-v-w
    return red((u+t-w,r+2*t-w,s+v-t+3*w),n)

def step(x,y,n):
    return red(add(x,scale(-1,y)),n)

def pair(x,e,n):
    if not e:
        return (2,0,0),x
    a,b = x,step(square(x,n),(2,0,0),n)
    for bit in bin(e)[3:]:
        c = step(times(a,b,n),x,n)
        t = step(square(a if bit=='0' else b,n),(2,0,0),n)
        a,b = (t,c) if bit=='0' else (c,t)
    return a,b

def single(x,e,n):
    """只算正指数 e 的一个迹，剥离末尾零位。"""
    if e<=0:
        raise ValueError("需要正指数")
    j = 0
    while e%2==0:
        j += 1
        e //= 2
    if e>1:
        u,v = pair(x,e//2,n)
        x = step(times(u,v,n),x,n)
    for _ in range(j):
        x = step(square(x,n),(2,0,0),n)
    return x

def short(x,A,B,n):
    # 七倍迹用 X((X²−7)X²+14)X²−7X。
    while B>7:
        u = square(x,n)
        v = times(step(u,(7,0,0),n),u,n)
        v = times(add(v,(14,0,0)),u,n)
        x = times(step(v,(7,0,0),n),x,n)
        B //= 7
    while A>2:
        x = step(square(x,n),(2,0,0),n)
        A //= 2
    return x

def shape(n):
    a,b,m = 1,1,n+1
    while not m%2:
        a,m = 2*a,m//2
    while not m%7:
        b,m = 7*b,m//7
    return a,b,m

def candidates(n,lift=2):
    a,b,_ = shape(n)
    l = a*b
    h = max(a+1,isqrt(b))
    if lift:
        r = (3*pow(b,-1,a))%a
        h = max(h,(isqrt(4*b*r-3)-1)//2)
    factor = 2 if lift==2 else 1
    for typ,low,high,mod,c in [(1,l+1,l-1,factor*l*l if lift else l,n-1 if lift else -2),
                               (2,h,max(a-1,isqrt(b),h-2),factor*a*a*b if lift else l,
                                n-1 if lift else -2)]:
        if low*high>n:
            continue
        if typ==2:
            m = mod//b
            c += m*((1-c)*pow(m,-1,b)%b)
        lo,hi = high-n//high,n//low-low
        for delta in range(lo+(c-lo)%mod,hi+1,mod):
            yield typ,delta

def finish(n,lift=2):
    seen = set()
    cnt = roots = 0
    for typ,d in candidates(n,lift):
        cnt += 1
        v = d*d+4*n
        if any(not any(i*i%r==v%r for i in range(r)) for r in (3,5,7,11,13)):
            continue
        roots += 1
        s = isqrt(v)
        if s*s==v:
            x,y = (s-d)//2,(s+d)//2
            assert x*y==n and min(x,y)>1
            seen.add((x,y))
    return seen,cnt,roots


# 三个固定离散对数表，零没有条目。
LOGS = {l:{pow(g,h,l):h for h in range(l-1)} for l,g in ((29,2),(43,3),(71,7))}
TARGET = ((0,-1,0),(2,0,-1),(-1,1,1))

def pick(n):
    if n<=1 or n%14!=13:
        return None
    for i,j in Y0:
        if not n%i or not n%j:
            continue
        a = LOGS[i][n%i]%7
        if a and (LOGS[j][n%j]+(n//2)*(j//2))%2:
            return i,j,red(TARGET[min(2*a%7,-2*a%7)-1],n)
    return None

def accept(n,y):
    t = pick(n)
    if t is None or type(y) is not tuple or len(y)!=3:
        return False
    if any(type(x) is not int or not 0<=x<n for x in y):
        return False
    a,b,_ = shape(n)
    return short(y,a,b,n)==t[2] and not finish(n)[0]

def produce(n):
    """失败只表示该入口没有制证，须交给回退。"""
    t = pick(n)
    if t is None:
        return None
    i,j,_ = t
    m = shape(n)[2]
    y = single(read(i,j,n),m,n)
    return y if accept(n,y) else None

def deterministic(n):
    """一位模式的共同判定。两端均需计算。"""
    t = pick(n)
    if t is None:
        return False
    i,j,target = t
    return single(read(i,j,n),(n+1)//14,n)==target and not finish(n)[0]

def fixed7(a,b):
    t,h = 2*(a*a-7*b*b),a*a+7*b*b
    return (t**7-7*t**5*h**2+14*t**3*h**4-7*t*h**6,h**7)

SCALAR = {j:fixed7(a,b) for j,a,b in ((2,1,1),(29,1,2),(43,6,1),(71,8,1))}

def scalar(n):
    """七进指数为一时只需二次子域的基环迹。"""
    if n<=1 or n%14!=13 or (n+1)%49==0:
        return False
    if n%4==1:
        return not finish(n)[0]
    for j,(x,h) in SCALAR.items():
        if j==2:
            if n%8!=3:
                continue
        elif not n%j or (LOGS[j][n%j]+(n//2)*(j//2))%2==0:
            continue
        x %= n
        t = (x+((-x*pow(n,-1,h))%h)*n)//h
        e = (n+1)//28
        while not e%2:
            e //= 2
        if e>1:
            u,v = t,(t*t-2)%n
            for bit in bin(e//2)[3:]:
                z = (u*v-t)%n
                if bit=='0':
                    u,v = (u*u-2)%n,z
                else:
                    u,v = z,(v*v-2)%n
            t = (u*v-t)%n
        d = (n+1)//(28*e)
        while d>1:
            t = (t*t-2)%n
            d //= 2
        return t==0 and not finish(n)[0]
    return False
