"""与独立整模迹递推对照，每次只运行一个可重放分片。"""
import sys
from math import gcd
from lucas_quart import D, jacobi
from lucas_blend_stack import Machine, LANES, bits


def oracle(j):
    h = 6**j
    n = h**4+h*h-1
    t = -pow(13, -1, n) % n
    a, b = D(t, h**3, n), D(t, h, n)
    x, y = D(a, h//6, n), D(b, h//6, n)
    ok = (x*x+y*y-x*y-3) % n == 0 and (x+y+3) % n != 0
    return n, bits(a, n.bit_length())+bits(b, n.bit_length()), ok


def compare(j, lanes):
    n, w, ok = oracle(j)
    assert ok == (j == 8)
    for proof in (None, w):
        rows = []
        for blend in (False, True):
            machine = Machine(lanes, blend)
            assert machine.run(bits(n), proof) == ok
            assert machine.out == (w if ok and proof is None else [])
            assert machine.read == n.bit_length()+1+(len(w)+1 if proof else 0)
            assert machine.halt == 1
            print(j, lanes, "外验" if proof else "生成", "混" if blend else "旧",
                  *machine.report(), machine.maxcarry, dict(machine.cost), flush=True)
            rows.append(machine)
        a, b = rows
        diff = a.batches-b.batches
        assert a.rounds-b.rounds == diff*(2*j+4)
        assert a.report()[-1]-b.report()[-1] == 4*diff*(2*j+4)*(2*j*(a.width+1)+1)


def reject():
    # 恶意输入包括合法宽度的非同源字段、缺位、越界、尾位和错误形状。
    n, w, _ = oracle(8)
    b = n.bit_length()
    for v in (w[:-1], w+[0], bits(n, b)+w[b:], w[:b]+bits(n, b),
              [0]*(2*b), bits(n-1, b)+bits(2, b), w[b:]+w[b:]):
        assert not Machine(4, True).run(bits(n), v)
    for j in (1, 3, 6):
        h = 6**j
        assert not Machine(1, True).run(bits(h**4+h**2-1))
    for x in (0, 1, n-1, n+1, 6**9+6**4-1, 6**7+6**4-1, 6**12+6**5-1):
        assert not Machine(2, True).run(bits(x), w)
    # 交换两字段仍通过，说明验证不检查字段来源。
    assert Machine(4, True).run(bits(n), w[b:]+w[:b])
    print("恶意字段、形状、交换对照通过")


def numerical():
    assert jacobi(13) == (-4, -3)
    assert {j for j in range(6) if pow(36, j, 13) in (3, 4, 9)} == {2, 4, 5}
    assert all(pow(r, 4, 13) != 1 and pow(r, 6, 13) == 12 for r in (6, 11))
    for h in range(2, 9):
        for r in range(1, 6):
            z = 2**h*3**r
            n = z**4+z*z-1
            assert gcd(n, z) == 1
            if z*z % 13 in (3, 4, 9):
                assert n % 13 in (6, 11)
    for h in (12, 36, 48, 72):
        p = h**4+h*h-1
        if not all(p % d for d in range(2, h*h+1)):
            continue
        count = 0
        for t in range(p):
            x = D(t, h**4//6, p)
            y = D(t, h*h//6, p)
            count += (x*x+y*y-x*y-3) % p == 0 and (x+y+3) % p != 0
        assert count == (p+1)//6
        print("均匀迹", h, count)
    print("起点与余类通过")


if __name__ == "__main__":
    arg = sys.argv[1]
    if arg == "reject":
        reject()
    elif arg == "number":
        numerical()
    else:
        lane = int(arg)
        assert lane in LANES
        for index in (2, 4, 5, 8):
            compare(index, lane)
