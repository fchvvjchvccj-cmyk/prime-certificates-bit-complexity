"""独立复算 149197 位全一串的试除、双步筛、换帧和八列驻留时钟。"""
from math import gcd, isqrt


def deadline(b):
    acc = 0
    while b > 64:
        q = b // 2 + 2
        acc += b * (q - 1)
        b = q
    return acc


def main():
    b, k = 149197, 16384
    n = (1 << b) - 1
    assert all(b % i for i in range(2, isqrt(b)+1))
    assert gcd(n, 111546435) == 1
    assert all((((1 << h)-1)*n+1) % 4 == 2 for h in range(2, 362))
    s = b.bit_length()
    rounds = 2*s+5
    for j in range(1, rounds+1):
        assert all(n % (2*i*b+1) for i in (4*j-b % 4, 4*j))
    p = 2*(4*(rounds+1)-b % 4)*b+1
    assert p == 49831799 and n % p == 0
    assert all(p % i for i in range(2, isqrt(p)+1))
    cols = (b+k+1)//k
    assert cols == 10
    for mark in (19, 27):
        v = mark * pow(2, -k*cols, p) % p
        assert v*v % p != 1 and pow(v*v, 24915899, p) == 1
    a = isqrt(b)
    count = sum(b//j for j in range(1, b))
    assert count == 2*sum(b//j for j in range(1, a+1))-a*a-1 == 1800437
    trial = 9*b-4*b.bit_count()+7*s+4+count*(16*s+4)+b+4*s+2
    width = 2*s+3
    extra = (33*b+14*s-16*b.bit_count()+23+rounds*((b+1)//2+1)*(28*width+4)
             + b+7*width+2)
    front = 2*b+trial+extra
    assert (trial, extra, front) == (527219742, 3357298704, 3884816840)
    # 这一项采用 TenFront.charged 在内核里核实的原抽样装帧价格。
    paid = front + 9 + 190881234
    convert = (14*k+8)*cols+4
    assert convert == 2293844
    limit = deadline(b)
    assert limit == 14840381830
    for length in range(1, 12755):
        trips = (length*cols+1)//2
        span = (3*k+2)*8
        price = paid + convert + length + 2*span + trips*((12*k+8)*(cols-8)+4) + length
        assert price == 4078778391 + 1966182*length
        assert (price < limit) == (length <= 5473)
        if length in (2500, 5473, 5474):
            print(length, price, limit-price)
    print("试除趟数", count, "前置费用", front, "进入后端的累计费用", paid)


if __name__ == "__main__":
    main()
