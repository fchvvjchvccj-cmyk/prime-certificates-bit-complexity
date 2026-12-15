"""两栈只计随机字或证书的传输和循环控制。没有实现候选空集裁决。"""
from fractions import Fraction
from math import isqrt
from collections import Counter


def interface(b, W, copy, length):
    A, B = [], []
    lanes, phase = 0, 0
    ops = Counter()
    # 指令一读取输入长度，每满两组推入一个槽，三槽中的后两个置标记。
    for _ in range(b):
        ops[1] += 1
        lanes += 1
        if lanes == 2*W:
            A.append(phase != 0)
            ops[3] += 1
            phase = (phase+1) % 3
            lanes = 0
    ops[1] += 1
    tail = (2*W*phase+lanes+2)//3+4-W*max(0, phase-1)
    extra = (lanes+1)//2+6
    assert 4 <= tail <= 2*W+4
    left = False
    stock = 0
    final = False
    used = 0
    while True:
        hunt = not final and stock == 0
        if not hunt:
            stock -= 1
        while A:
            flag = A.pop()
            ops[6 if left else 4] += 1
            if hunt and flag:
                flag = hunt = False
                stock = W-1
            B.append(flag)
            ops[3 if left else 5] += 1
            used += W
            ops[2] += W
            if copy:
                ops[7] += W
        ops[6 if left else 4] += 1
        used += extra
        ops[2] += extra
        if copy:
            ops[7] += extra
        if hunt:
            final = True
            stock = tail-1
        if final and not stock:
            break
        A, B = B, A
        left = not left
    if not copy:
        ops[2] += 1
    ops[0] += 1
    return used, ops, length == used


def bill(b, W, copy):
    k, L, S = (b+2)//3+4, (b+1)//2+6, b//(2*W)
    return b+1+S+k*(2*S+1)+(1+copy)*k*L+(not copy)+1


def run():
    for W in (1, 3, 16, 31):
        for b in list(range(2, 130))+[255, 256, 511, 1024]:
            m = ((b+2)//3+4)*((b+1)//2+6)
            for copy, length in [(True, m), (False, m-1), (False, m), (False, m+1)]:
                used, ops, ok = interface(b, W, copy, length)
                assert used == m and ok == (length == m) and sum(ops.values()) == bill(b, W, copy)
    for b in (64, 256, 1024, 131072):
        k = (b+2)//3+4
        L = (b+1)//2+(b-1).bit_length()
        assert 8*247**2 < 704**2 and 3*k >= b+12
        print('b,k,L,raw,short,gen,ver', b, k, L, k*L, k*((b+1)//2+6),
              bill(b, 16, True), bill(b, 16, False))
    # 不强制渐近安排，按给定 h 和截断找足够的整块数。下取整平方根保证保守。
    for b, h, B in [(4096, 2, 128), (131072, 2, 256), (131072, 3, 512)]:
        L = (b+1)//2+(b-1).bit_length()
        rho = (Fraction(1, 3**h)+Fraction(2*h-1, isqrt(B)))*(1+Fraction(2, b))
        assert rho < 1
        # 用精确整数幂及二分，样例只作分块概率上界的参数核对。
        lo, hi = 0, 2*b
        while lo+1 < hi:
            m = (lo+hi)//2
            if (rho.numerator**(2*m) << (b+12)) < rho.denominator**(2*m):
                hi = m
            else:
                lo = m
        print('block b,h,B,rho,blocks,tests,seed bits', b, h, B, rho, hi, B*B+h*hi, (L-1)*hi)


if __name__ == '__main__':
    run()
