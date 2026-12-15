"""独立复算位长试除的往返次数、费用与新旧反例。"""
from math import isqrt


def trial(b):
    # 返回拒绝标志、退出时的候选与往返次数，第一趟把零改成一。
    trips = 1
    for d in range(2, b):
        trips += 1
        r = d
        while r < b:
            r += d
            trips += 1
        if r == b:
            return True, d, trips
    return False, b, trips + 1


def check(b):
    hit, i, j = trial(b)
    factor = next((d for d in range(2, isqrt(b) + 1) if b % d == 0), b)
    assert (hit, i) == (factor < b, factor)
    # 最后一轮若准确命中则省去一次越界，否则最后一次自增到 b。
    assert j == i + sum(b // d for d in range(2, min(i + 1, b))) - hit
    s = b.bit_length()
    assert j <= b * (s + 2)
    t = 2*b + 9*b - 4*b.bit_count() + 7*s + 4 + j*(16*s+4) + i + 4*s + 2
    bound = 13*b + 11*s + 9 + b*(s+2)*(16*s+4)
    assert t + 3 <= bound
    if b >= 131072:
        assert 16*bound <= b*b
    if b >= 4194304:
        assert 300*bound <= b*b
    return hit, i, j, t, t + 3, bound


def main():
    for b in range(2, 1025):
        check(b)
    for b in [131071, 131072, 131073, 147503, 220729, 4194304]:
        print(b, *check(b))
    b = 147503
    p = 2*b+1
    assert pow(2, b, p) == 1
    for x in (19, 27):
        v = x * pow(2, -163840, p) % p
        assert pow(v, 2*b, p) == 1 and pow(v, 2, p) != 1
        print(x, v, pow(v, 2, p))
    cost = 10*(3*16384+2) + 3188*5*((12*16384+8)*5+4) + 3188
    j, deadline = b, 0
    while j > 64:
        q = j//2 + 2
        deadline += j*(q-1)
        j = q
    assert cost > deadline
    print(cost, deadline, cost-deadline)


if __name__ == "__main__":
    main()
