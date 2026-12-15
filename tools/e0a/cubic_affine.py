"""云端双栈小控制器。展开自适应二进约化，测试进位、符号及回程右移。"""
from itertools import product
from functools import lru_cache


# 形式 (a,b,c,e) 表示 (ax+by+c)/2^e，走到该节点时整除。
def combine(u, v, k):
    h = max(u[3], v[3])
    return tuple((x << (h-u[3]))+k*(y << (h-v[3])) for x, y in zip(u[:3], v[:3]))+(h,)


def half(u):
    return u[:3]+(u[3]+1,)


@lru_cache(None)
def tree(K):
    r = []
    def rec(x, y, t):
        if t == K:
            return (x, y)
        diff = combine(x, y, -1)
        s = len(r)
        r.extend((x, y, diff))
        zero = (0, 0, 0, 0)
        return [s, (x, y), rec(combine(zero, x, -1), y, t+1),
                rec(half(x), y, t+1), rec(x, half(y), t+1),
                rec(y, x, t+1), rec(half(diff), y, t+1)]
    top = rec((1, 0, 0, 0), (0, 1, 0, 0), 0)
    return top, r


def batch(a, hi, K):
    # 数据栈顶是列表最后一项。所有可能路径只占用控制状态。
    top, forms = tree(K)
    cost = 0
    m = 2
    for phase in range(2):
        b = [0]
        cost += 1
        car = [w[2] for w in forms]
        low = [0]*len(car)
        seen = [False]*len(car)
        pos = 0
        while True:
            cost += 1
            if not a.pop():
                break
            x, y = a.pop(), a.pop()
            cost += m
            out = []
            for i, (p, q, c, e) in enumerate(forms):
                v = car[i]+p*x+q*y
                car[i], bit = divmod(v, 2)
                assert abs(car[i]) <= abs(p)+abs(q)+abs(c)
                seen[i] |= bool(bit)
                if pos == e:
                    low[i] = bit
                out.append(bit)
            b.extend((x, y) if not phase else out)
            b.append(1)
            cost += m+1
            pos = min(pos+1, K+1)
        high = [u+p*hi[0]+q*hi[1] for u, (p, q, c, e) in zip(car, forms)]
        if not phase:
            stop = False
            while isinstance(top, list):
                i = top[0]
                if any(high[j] == 0 and not seen[j] for j in (i, i+1)):
                    top, stop = top[1], True
                elif high[i] < 0:
                    top = top[2]
                elif not low[i]:
                    top = top[3]
                elif not low[i+1]:
                    top = top[4]
                elif high[i+2] < 0:
                    top = top[5]
                else:
                    top = top[6]
            forms = top
        else:
            buf = [u % (1 << w[3]) for u, w in zip(high, forms)]
            hi = tuple(u >> w[3] for u, w in zip(high, forms))
            assert all(u in (-1, 0) for u in hi)
        a.append(0)
        cost += 1
        while True:
            cost += 1
            if not b.pop():
                break
            digits = [b.pop(), b.pop()][::-1]
            cost += m
            if phase:
                for i, w in enumerate(forms):
                    digits[i], buf[i] = divmod(2*buf[i]+digits[i], 1 << w[3])
            a.extend(digits[::-1]+[1])
            cost += m+1
        if phase:
            assert not any(buf)
    return hi, stop, cost


def basic(x, y):
    if not x or not y:
        return x, y
    if x < 0:
        return -x, y
    if not x % 2:
        return x//2, y
    if not y % 2:
        return x, y//2
    if x < y:
        return y, x
    return (x-y)//2, y


def test():
    cnt = 0
    for K in (1, 2, 3, 4):
        for n in (5, 9, 17):
            mask = (1 << n)-1
            for x, y in product((-mask, -3, -1, 0, 1, 2, 7, mask), (0, 1, 2, 3, 8, mask)):
                a = [0]
                for j in reversed(range(n)):
                    a.extend([(y >> j) & 1, (x >> j) & 1, 1])
                hi = x >> n, y >> n
                while True:
                    hi, stop, cost = batch(a, hi, K)
                    assert cost == 2*(4*3*n+4) and len(a) == 3*n+1
                    for _ in range(K):
                        x, y = basic(x, y)
                    for i, u in enumerate((x, y)):
                        v = (hi[i] << n)+sum(a[-2-i-3*j] << j for j in range(n))
                        assert u == v
                    cnt += 1
                    if stop:
                        break
    print("batches", cnt, "tracks", 2, "guards", [len(tree(k)[1]) for k in range(1, 5)])


if __name__ == "__main__":
    test()
