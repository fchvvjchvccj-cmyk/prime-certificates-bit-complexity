"""用统一的整数权重消去窗口位置，复核最坏模数倍数和取整误差。"""
from fractions import Fraction as Q
from recover_pair import inputs, strip, semi, recover, strict, disk
from math import isqrt, gcd
from hidden_select import predict as old_rate
from cubic_recover import factors


def bounds(M, K, j=1024):
    # log_C M 的上界按 768 位下端估计，K 是额外容纳的三部指数比例。
    good = []
    for d in range(2,99,2):
        D = d+1
        for a in range(d//2+1):
            b = d//2-a
            cost = (Q(a*(a+1))+M*b*(b+1))/(d*D)
            loss = Q(1,j)+Q(1,768)+(Q(1,2)+Q((D-1).bit_length(),d))/768
            gain = Q(4*a,9*d)-cost-loss
            if gain > 0:
                good.append((d,a,b,gain))
    first = min(good)
    print('K',K,'min',first,'96',max((x for x in good if x[0]==96),key=lambda x:x[3]))
    return first


def finite():
    n,C,F,H = inputs()
    K = 1
    while 3**(128*K) < C:
        K += 1
    for case,M,cap in [('plain',64*(C-1),1+Q(6,768)),
                       ('slice',64*3**(K-1)*((C-1)//H),Q(7,9)+Q(1,128)+Q(6,768))]:
        d,a,b,_ = bounds(cap,K if case=='slice' else 0)
        # 对全部窗口，代入 U=2L 后 L 的幂完全消去。
        for D in (d+1,97):
            good = [(i,D//2-i) for i in range(D//2+1)
                    if strict(C,M,H,1,2,D-1,i,D//2-i)]
            assert good and (D==97 or (a,b) in good)
            print(case,D,'sample',good)
        for d0 in range(2,d+1,2):
            if any(strict(C,M,H,1,2,d0,i,d0//2-i) for i in range(d0//2+1)):
                print(case,'sample even min',d0+1)
                break


def rate(C,H):
    h = strip(H)[0]
    E = 4*strip(C-1)[1]
    score = Q(1)
    for r in factors(C):
        s,d = strip(r-1)
        if s<h:
            return Q(0)
        score *= Q(gcd(E,d),d)*(1-Q(1,3**(s-h+1)))
    return score


def cases():
    from cubic_gate import prime_small
    examples = counters = delta = repeats = 0
    for C in range(7,100001,6):
        H = 3
        while H**9<C*C:
            H *= 3
        if (C-1)%H:
            continue
        q = rate(C,H)
        if q<Q(1,16):
            continue
        ff = factors(C)
        if sum(ff.values())==1:
            continue
        examples += 1
        for p in ff:
            a,d = strip(p-1)
            h = strip(H)[0]
            e = d//gcd(d,4*strip(C-1)[1])
            assert 1<=e<=16 and a>=h and d*e>0
            for K in (1,2,4):
                J = H*3**((a-h)//K*K)
                assert (p-1)%J == 0 and (4*e*3**(K-1)*((C-1)//H))%((p-1)//J)==0
            assert a>=2*h or 4*e*(C-1)%((p-1)//H)==0
        if sum(ff.values())>len(ff):
            repeats += 1
        if len(ff)!=2 or sum(ff.values())!=2:
            continue
        p,r = sorted(ff,key=lambda x:strip(x-1)[0])
        a,u = strip(p-1)
        b,v = strip(r-1)
        g = gcd(u,v)
        u,v = u//g,v//g
        assert q<=Q(gcd(u,4)*gcd(v,4),u*v)<=Q(4,u*v)
        if a<b:
            delta += 1
            assert a==strip(C-1)[0]
            k,j = divmod(b-a,2)
            R = isqrt(C//(u*v*3**j))
            assert R//3**k==g*3**a
        assert semi(C,H)[0] == min(p,r)
        counters += 1
    print('small',examples,'repeats',repeats,'semi',counters,'distinct valuations',delta)
    assert prime_small(7) and rate(91,3)==Q(4,9) and old_rate(91,3)==0


if __name__=='__main__':
    finite()
    cases()
