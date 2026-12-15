"""按真实筛表、精确整数门槛与前缀共享费用选层。"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
from race_jac import (primes, replay_plan, enough, layer, perfect, require, Reject,
                      root_up, small_clear)
from race_split import signed_order


@lru_cache(maxsize=2)
def catalogue():
    # 小规模固定目录。用一列的最大前缀支付该列全部层的费用。
    table = tuple(primes(131071))
    return tuple((l, m, tuple(p for p in table if p % layer(m, l)[0] == 1))
                 for l, m in [(3, 9), (3, 27), (7, 21)]+[
                     (p, (p-1)//2) for p in primes(79) if p % 4 == 3 and p > 11])


def plan(n, cost):
    b = n.bit_length()
    require(24 <= b <= 100)
    top = isqrt(n).bit_length()
    umax = min(24, top-1)
    umin = max(2, umax-4)
    require(1 < umin)
    columns = []
    for ell, m, ps in catalogue():
        require(n % ell)
        d, _ = signed_order(n, layer(m, ell)[0])
        if d < m//2:
            continue
        # 字长相同的前缀用最大的可得 P 作存在性检查，通过再二分。
        vals = [p for p in ps[:512] if n % p]
        need = {}
        for u in range(umin, top):
            start = 0
            for end in range(1, len(vals)+1):
                if end < len(vals) and vals[end].bit_length() == vals[end-1].bit_length():
                    continue
                def test(k):
                    cost['compares'] += 1
                    return enough(b, u, u+1, m, m//d, vals[k-1], k, ell)
                if test(end):
                    lo, hi = start, end
                    while lo+1 < hi:
                        h = (lo+hi)//2
                        if test(h):
                            hi = h
                        else:
                            lo = h
                    need[u] = hi
                    break
                start = end
        choices = []
        for k in sorted(set(need.values())):
            mask = sum(1 << (j-umin) for j, z in need.items() if z <= k)
            # 比较用的公开代理费用，含和项及宽卷积的维数，不声称等于机器步数。
            price = sum(vals[:k])+k*2*m*b*(b-1+n.bit_count()-1)
            choices.append((mask, price, (ell, m, k, vals[k-1])))
        if choices:
            columns.append(choices)
    full = (1 << (top-umin))-1
    dp = {0: (0, ())}
    for col in columns:
        nxt = dp.copy()
        for mask, (total, rows) in dp.items():
            for bits, price, info in col:
                k = mask | bits
                pair = total+price, rows+(info,)
                if k not in nxt or pair < nxt[k]:
                    nxt[k] = pair
        dp = nxt
        cost['states'] += len(dp)
        require(len(dp) < 20000)
    best = []
    for start in range(umin, umax+1):
        need = full ^ ((1 << (start-umin))-1)
        for mask, (value, rows) in dp.items():
            if mask & need == need:
                best.append((value+b*start*root_up(1 << start), start, rows))
    require(best)
    _, start, rows = min(best)
    return start, rows


def certify(n, word, cost=None, record=None):
    if type(n) is not int or n < 5 or gcd(n, 6) != 1 or type(word) is not str or word != '1':
        return False
    if cost is None:
        cost = Counter()
    try:
        require(not perfect(n, cost))
        u0, rows = plan(n, cost)
        if record is not None:
            require((u0, rows) == record)
        cost['cut'] = u0
        small_clear(n, 1 << u0, cost)
        covered = set()
        for ell, m, k, X in rows:
            C, _ = layer(m, ell)
            I = m//signed_order(n, C)[0]
            ps = [p for p in primes(X) if p % C == 1 and n % p]
            require(len(ps) == k and ps[-1] == X)
            for u in range(u0, isqrt(n).bit_length()):
                # 重验该前缀内所有可能的位宽，不能只用最后一个大 X。
                if any(enough(n.bit_length(), u, u+1, m, I, p, j, ell)
                       for j, p in enumerate(ps, 1)
                       if j == k or ps[j].bit_length() > p.bit_length()):
                    covered.add(u)
            replay_plan(n, ell, [(m, X, k)], cost)
            cost['dimension'] += k*m
        require(len(covered) == isqrt(n).bit_length()-u0)
        return True
    except Reject:
        return False


def make(n, cost=None):
    if certify(n, '1', cost):
        return '1'
