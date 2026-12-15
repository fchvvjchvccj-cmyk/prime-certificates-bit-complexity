"""第五轮 Lucas 计划与按需二幂前缀的同输入对照。
通过 PYTHONPATH 指向主仓 R0101 的 tools，仅调用整数算术。
"""
from math import gcd, prod
from itertools import groupby

from experiment import require
from reached import cm, calls
from shared import trial
from single import prime
from prefix import scan
from lucas_dictionary import plan_dictionary
from lucas_flex import plan_lucas


def replay(plan, n, a):
    values = [1, a % n]
    for i, j in plan.parents:
        values.append(values[i]*values[j] % n)
    return values


def live(plan):
    # 给定拓扑序，只保留到最后一次使用。这里不计双栈访问、索引和搬运。
    left = [0]*(len(plan.parents)+2)
    for i, j in plan.parents:
        left[i] += 1
        left[j] += 1
    left[plan.half] += 1
    for _, i, b, _ in plan.tests:
        left[i] += 1
        left[b] += 1
    cur = peak = 1
    for k, (i, j) in enumerate(plan.parents, 2):
        for v in (i, j):
            left[v] -= 1
            cur -= int(left[v] == 0)
        cur += int(left[k] > 0)
        peak = max(peak, cur)
    return peak


def equivalent(plan, n, a, factors):
    require(plan.verify(factors), "下标或指数关系错误")
    v = replay(plan, n, a)
    neg = v[plan.half] == n-1
    yes = neg and all(gcd(v[i]-s*v[b], n) == 1 for _, i, b, s in plan.tests)
    require(yes == plan.check(a), "两次重放不一致")
    require(yes == (pow(a, n-1, n) == 1 and
                    all(gcd(pow(a, (n-1)//q, n)-1, n) == 1 for q in factors)), "Lucas 条件改变")
    if neg:
        original = shifted = 1
        for q, i, b, s in plan.tests:
            diff = (v[i]-s*v[b]) % n
            old = (pow(a, (n-1)//q, n)-1) % n
            require(gcd(diff, n) == gcd(old, n), "差值整除性改变")
            shifted = shifted*diff % n
            original = original*old % n
            require(gcd(shifted, n) == gcd(original, n), "累计因子改变")
    return yes


def decompose(n):
    t = (n-1) & (1-n)
    return (n-1)//t, t.bit_length()-1


def ladder(n, a, odd, use_plan=False):
    # 完整二幂段必须排在最前。只从低指数往上，每次平方后比较两个符号。
    u, s = decompose(n)
    require(1 < a < n and n % 2 and prod(odd) == u, "前缀形状不符")
    cut = (n.bit_length()+1)//2
    if use_plan:
        p = plan_dictionary(2*u, [2])
        require(p.verify([2]), "奇部短链错误")
        x = replay(p, n, a)[p.half]
        cnt = len(p.parents)
        require(x == pow(a, u, n), "奇部重放错误")
    else:
        x = pow(a, u, n)
        cnt = calls(u)
    f = c = 1
    h = u
    sign = 1
    if x != 1:
        for j in range(s):
            if x == n-1:
                sign = -1
                f = 1 << (j+1)
                break
            if x == 1 or j+1 == s:
                return False, cnt, "非二幂根", j
            x = x*x % n
            h *= 2
            cnt += 1
    level = f.bit_length()-1
    # 短表上的直接实现。键为不同奇素数，批吞方式另计。
    for q, copies in groupby(odd):
        if f.bit_length() > cut:
            break
        used = False
        for _ in copies:
            if f.bit_length() > cut:
                break
            e = h*(1+(sign == -1))
            if e.bit_length() <= cut:
                return False, cnt, "过短", level
            require(q > 1 and q % 2 and h % q == 0 and e//q % f == 0, "奇部请求非法")
            if not used:
                y = pow(a, h//q, n)
                cnt += calls(h//q)
                if y == sign % n:
                    h //= q
                    continue
                used = True
                require(prime(q), "保留项未认证")
                c = c*(y-sign) % n
                if not c:
                    return False, cnt, "零积", level
            f *= q
    win = f.bit_length() > cut
    return win, cnt, "通过" if win else "未达标", level


def regression():
    total = mixed = new = newodd = 0
    for n in range(5, 360, 2):
        u, s = decompose(n)
        qs = trial(u)
        for a in range(2, n):
            for odd in (qs, qs[::-1]):
                original = scan(n, a, [2]*s+odd, prime, True)
                win, _, _, lvl = ladder(n, a, odd)
                require(win == original.accepted, "正向判据与按需决定不一致")
                require(not win or prime(n), "合数误接收")
                total += 1
                mixed += int(win and lvl < (n.bit_length()+1)//2)
                new += int(win and pow(a, (n-1)//2, n) != n-1)
                newodd += int(win and lvl == 0)
    print("小回归/依赖奇部的成功/半幂未负但成功/纯奇阶成功", total, mixed, new, newodd)


def example(n, factors, offsets, kind):
    u, s = decompose(n)
    b = n.bit_length()
    w = 1+3*b//8
    allq = sorted(set([2]+factors))
    require(prod(factors) == u and all(prime(q) for q in factors), "奇部分解")
    plan = {}
    for tag, qs in [("全表", allq), ("仅二", [2])]:
        old = plan_lucas(n-1, qs)
        new = plan_dictionary(n-1, qs)
        quick = plan_dictionary(n-1, qs, mode="quick")
        require(len(new.parents) <= len(old.parents), "新链变长")
        require(all(p.verify(qs) for p in (old, new, quick)), "Lucas 链错误")
        print("Lucas", kind, b, tag, "因子", qs, "四/五/快", old.counts, new.counts,
              quick.counts, "峰值", live(new), "非零平移", sum(int(t[2] != 0) for t in new.tests))
        plan[tag] = new
    for offset in offsets:
        require(0 <= offset < 2**w, "短字越界")
        a = 2**w+offset
        before = scan(n, a, [2]*s+factors, prime, True)
        is_full = equivalent(plan["全表"], n, a, allq)
        neg = equivalent(plan["仅二"], n, a, [2])
        win, cnt, stage, t = ladder(n, a, factors, True)
        require(before.accepted == win, "大样本判据不同")
        same = ladder(n, a, factors, False)
        gamma = (b+33)//32
        tick = 648*gamma**2+652*gamma+6
        print("路径", kind, b, offset, "全表/半负/按需", is_full, neg, win, "二阶指数", t,
              "复用/正向二进制/正向字典", before.count(), same[1], cnt, stage,
              "全写", b*cnt, "按次K32", cnt*tick, "V", cm(b, 0))


def main():
    regression()
    for j, s, root in [(149,57,3), (697,118,3), (8263,498,3), (131739,2030,5)]:
        n = j*2**s+1
        require(2**(2*s)>n and pow(root,(n-1)//2,n)==n-1, "素数样例缺阶证据")
        x = 2**(1+3*n.bit_length()//8)
        i = next(i for i in range(2,128) if pow(x+i,(n-1)//2,n)==n-1)
        example(n, trial(j), [0,1,i], "素数")
    for u in range(2**31+1, 2**31+1001, 2):
        p = u*2**33+1
        if pow(2,p-1,p)==1 and any(pow(a,(p-1)//2,p)==p-1 for a in range(3,30)):
            require(2**66>p, "小余数超界")
            print("临界素数", p)
            example(p, trial(u), [0,1], "临界素数")
            break
    else:
        raise AssertionError("找不到临界素数")
    example(2**64+1, [], [0,1], "合数")


if __name__ == "__main__":
    main()
