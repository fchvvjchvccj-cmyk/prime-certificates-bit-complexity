"""按冻结指令逐位装帧。算术段由 Lean 的 ForceLoop.run 计时，另用整数运算核对缩放。"""


def price(b, k, s):
    ncols = (b+k+1)//k
    w = (3*k+2)*ncols
    return 2*b + 3*w + 6 + s*(ncols*((12*k+8)*ncols+4)+2)


def deadline(b):
    acc = 0
    while b > 64:
        q = b//2+2
        acc += b*(q-1)
        b = q
    return acc


def bits(x, length):
    return [(x >> j) & 1 for j in range(length)]


def loader(k, s):
    # 控制状态最多缓存一个列和固定长度的入口。拒绝停机指令由外侧计一次。
    prefix = []
    for i in range(s+1):
        v = yield "读输入", None
        if v != int(i == 0):
            return "旁路"
        prefix.append(v)
    short = False
    col = []
    for v in prefix:
        a = yield "读证书", None
        if a is None:
            short = True
        col.append((a or 0, v))
    while True:
        v = yield "读输入", None
        if v is not None:
            a = yield "读证书", None
            if a is None:
                short = True
            col.append((a or 0, v))
        if len(col) == k or v is None:
            pad = len(col) == k-1
            col.extend([(0, 0)]*(k-len(col)))
            yield "压乙", 1
            for lane in (0, 1):
                for pair in col:
                    yield "压乙", pair[lane]
            for _ in range(k+1):
                yield "压乙", 0
            col = []
            if v is None:
                if pad:
                    yield "压乙", 1
                    for _ in range(3*k+1):
                        yield "压乙", 0
                break
    yield "压乙", 0
    while True:
        v = yield "弹乙", None
        if v is None:
            break
        yield "压甲", v
    if short:
        return "拒绝"
    yield "压乙", 0
    for _ in range(s-1):
        yield "压乙", 1
    return "核心"


def check(n, cert, k, s, arithmetic=True):
    assert 0 < s < k-1 and n % (2 << s) == 1
    b = n.bit_length()
    read = iter(bits(n, b))
    words = iter(cert)
    a, t = [], []
    ticks = 0
    gen = loader(k, s)
    reply = None
    while True:
        try:
            cmd, value = gen.send(reply)
        except StopIteration as out:
            result = out.value
            break
        ticks += 1
        reply = None
        if cmd == "读输入":
            reply = next(read, None)
        elif cmd == "读证书":
            reply = next(words, None)
        elif cmd == "弹乙":
            reply = t.pop() if t else None
        elif cmd == "压乙":
            t.append(value)
        elif cmd == "压甲":
            a.append(value)
        else:
            raise AssertionError(cmd)
    assert list(words) == cert[b:]
    count = (b+k+1)//k
    w = (3*k+2)*count
    assert len(a) == w+1
    for j in range(count):
        assert a.pop() == 1
        for lane in (cert[:b], bits(n, b)):
            for i in range(j*k, (j+1)*k):
                assert a.pop() == (lane[i] if i < len(lane) else 0)
        for _ in range(k+1):
            assert a.pop() == 0
    assert a.pop() == 0 and not a
    if len(cert) < b:
        assert result == "拒绝" and ticks+1 == 2*b+3*w+6
        return False
    assert result == "核心" and t == [0]+[1]*(s-1)
    ticks += s*(count*((12*k+8)*count+4)+1)
    assert ticks+1 == price(b, k, s)
    if not arithmetic:
        return None
    r = 1 << (k*count)
    x = sum(v << i for i, v in enumerate(cert[:b]))
    z, inv = x, -pow(n, -1, r) % r
    for _ in range(s):
        yy = z*z
        z = (yy+(yy*inv % r)*n)//r
        assert 0 <= z < 2*n
    hit = (z+r) % n == 0
    assert hit == (pow(x*pow(r, -1, n), 1 << s, n) == n-1)
    return hit


def shaped_prime(s):
    # 每个素因子至少为 2^s+1，候选严格小于其平方。
    for h in range(1, 10000, 2):
        p = 1+(h << s)
        if pow(3, (p-1)//2, p) == p-1:
            assert p < ((1 << s)+1)**2
            return p, h
    raise AssertionError("没有找到阶证书")


if __name__ == "__main__":
    for b in range(6, 34):
        n = (1 << (b-1))+1
        for length in (0, b-1, b, b+19):
            check(n, [1]*length, 7, 4)
    p, h = shaped_prime(362)
    q, j = shaped_prime(363)
    print("精确赋值素数的奇部", h, j)
    for n in (p*(p+2**363), q, q**3):
        b = n.bit_length()
        r = 1 << (16384*((b+16385)//16384))
        if n == q:
            x = pow(3, j, n)*r % n
        elif n == q**3:
            x = pow(3, j*q*q, n)*r % n
        else:
            x = 5
        assert check(n, bits(x, b)+[1, 0]*10, 16384, 362) == (n != p*(p+2**363))
    # 大帧只运行真实装带。采用库的时钟公式，不在解释器中逐步运行数十亿条指令。
    n = p*((1 << (131072-p.bit_length())) + (1 << 362) + 1)
    assert n.bit_length() == 131072 and n % (1 << 363) == 1
    for length in (0, 131071, 131072, 131100):
        check(n, [1]*length, 16384, 362, False)
    for b in (131072, 131073, 147455, 149197, 163838, 163839, 1000000000):
        bill = price(b, 16384, 362)
        assert 5*bill <= 2*b*b and bill < deadline(b) < price(b, 16384, 911)
        print("位长、含停机、时限、差额", b, bill, deadline(b), deadline(b)-bill)
