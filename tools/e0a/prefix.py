"""按需请求、复用与共享幂的同输入对照。只测整数请求和已证明时钟的条件值。"""

from dataclasses import dataclass, field
from functools import lru_cache
from itertools import groupby
from math import gcd, prod

from experiment import require
from reached import calls, cm
from shared import Audit, finish, grouped, solve, trial
from single import prime


@dataclass
class Report:
    powers: list[int] = field(default_factory=list)
    certified: list[int] = field(default_factory=list)
    reuse: int = 0
    changed: int = 0
    requests: int = 0
    drops: int = 0
    stage: str = "域外"
    accepted: bool = False
    check: int | None = None

    def count(self):
        return sum(calls(d) for d in self.powers)


def scan(n, a, l, auth, memo):
    log = Report()
    if not (0 < a < n):
        return log
    e, f, c, seen = n-1, 1, 1, False
    known = {}
    cut = (n.bit_length()+1)//2
    stream = iter(l)

    @lru_cache(maxsize=None)
    def arithmetic(d):
        # 重复请求仍逐个记录并计费，解释器可复用整数结果，缩短对照试验时间。
        return pow(a, d, n)

    def power(d):
        log.powers.append(d)
        return arithmetic(d)

    while f.bit_length() <= cut:
        if e.bit_length() <= cut:
            log.stage = "过短"
            return log
        q = next(stream, None)
        if q is None:
            log.stage = "无请求"
            return log
        log.requests += 1
        if q < 2 or e % q or e//q % f:
            log.stage = "非法"
            return log
        if memo and q in known:
            log.reuse += 1
            log.changed += int(known[q] != e)
            f *= q
            continue
        v = power(e//q)
        if v == 1:
            e //= q
            seen = True
            log.drops += 1
            continue
        log.certified.append(q)
        if not auth(q):
            log.stage = "认证"
            return log
        known[q] = e
        f *= q
        c = c*(v+n-1) % n
    if not seen and power(e) != 1:
        log.stage = "主幂"
        return log
    log.check = c
    log.accepted = gcd(c, n) == 1
    log.stage = "通过" if log.accepted else "总互素"
    if log.accepted:
        require(any(d.bit_length() > cut and arithmetic(d) == 1 for d in log.powers),
                "成功路径无达标消去幂")
    return log


def compare(n, a, l, auth=prime):
    ref = scan(n, a, l, auth, False)
    out = scan(n, a, l, auth, True)
    require((ref.accepted, ref.stage, ref.requests, ref.drops) ==
            (out.accepted, out.stage, out.requests, out.drops), "控制流改变")
    require(len(ref.powers) == len(out.powers)+out.reuse, "幂请求数错误")
    require(len(ref.certified) == len(out.certified)+out.reuse, "认证数错误")
    require(len(out.certified) == len(set(out.certified)), "仍有重复认证")
    require((ref.check is None) == (out.check is None), "互素检查次数改变")
    require(out.check is None or (gcd(ref.check, n) == 1) == (gcd(out.check, n) == 1),
            "互素性改变")
    return ref, out


def cover_test():
    count, reused, changed = 0, 0, 0
    witness = None
    for n in range(2, 230):
        l = trial(n-1)
        for a in range(1, n):
            for x in (l, l[::-1], l[::2]+l[1::2], l[:1]+[0], [4]+l[2:], l+[2]):
                ref, v = compare(n, a, x)
                require(not ref.accepted or prime(n), "误接收合数")
                count += 1
                reused += v.reuse
                changed += v.changed
                if v.changed and not witness:
                    witness = n, a, x, ref.powers, v.powers, v.stage
    print("回归", count, "跳过", reused, "指数变化后跳过", changed, "首例", witness)


def report(n, i, l):
    b = n.bit_length()
    w = 1+3*b//8
    a = 2**w+i
    require(0 <= i < 2**w and prod(l) == n-1 and all(prime(x) for x in set(l)), "输入错误")
    ref, v = compare(n, a, l)
    sh, gr = Audit(), Audit()
    x = solve(n, a, l, False, sh)
    g = grouped(n, a, [(q, len(list(t))) for q, t in groupby(l)], False, gr)
    require(finish(n, x)[1] == finish(n, g)[1], "共享版输出不同")
    K, N = 32, (b+33)//32
    tick = (20*K+8)*N**2+(20*K+12)*N+6
    largest = max((d.bit_length()-1 for d in v.powers), default=0)
    bd = 2*b+2*w+4
    print("输入", b, i, "短字", w, "单表长", len(l), "共享", sum(sh.powers),
          "整段", sum(gr.powers), "按需", ref.stage, ref.requests, ref.drops,
          "原幂/认证/动作", len(ref.powers), len(ref.certified), ref.count(),
          "复用幂/认证/动作", len(v.powers), len(v.certified), v.count(),
          "最大指数减一位", largest, "按次全写", b*largest, "K32逐幂核", tick*v.count()+len(v.powers),
          "扫描器", bd, "V", cm(b, 0))


def main():
    for a, factors in [(5,[2]*5+[3]), (25,[2]*5+[3]), (43,[4,2,2,2,3])]:
        x, y = compare(97, a, factors)
        print("例", a, x.powers, y.powers, x.certified, y.certified, y.stage)
    cover_test()
    for j, e, root in [(149,57,3), (697,118,3), (8263,498,3), (131739,2030,5)]:
        n = j*2**e+1
        require(2**(2*e) > n and pow(root, (n-1)//2, n) == n-1, "缺少二幂阶认证")
        for i in [0, 1]:
            report(n, i, [2]*e + trial(j))
    report(2**64+1, 0, [2]*64)
    report(2**64+1, 1, [2]*64)


if __name__ == "__main__":
    main()
