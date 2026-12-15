"""只请求完整二部、奇部表为空时的路径。普通字与新版标记缩放字分开计算。"""

from experiment import require
from reached import cm, calls


def run(n, u, s, a):
    """逐步重放正负根入口。返回通过标志、模乘数、比较的余数个数、二部指数。"""
    require(n == u * 2**s + 1 and u % 2 == 1 and 0 < a < n, "输入不合规")
    x = pow(a, u, n)
    cut = (n.bit_length()+1)//2
    if x == 1:
        return False, calls(u), 1, 0
    for j in range(s):
        if x == n-1:
            return j+1 >= cut, calls(u)+j, j+1, j+1
        if x == 1 or j+1 == s:
            return False, calls(u)+j, j+1, -1
        x = x*x % n
    raise AssertionError("未经过出口")


def pick(n, u, s, k, marked, tag, level, upper):
    b = n.bit_length()
    w = 1 + 3*b//8
    count = (b+k+1)//k
    inv = pow(2, -k*count, n)
    for i in range(min(2**w, 4096)):
        x = 2**w + i
        if marked:
            x = 8*x + 3
        a = x*inv % n if marked else x
        if pow(a, 13, n) == a:
            continue
        ok, actions, compare, j = run(n, u, s, a)
        if level != j:
            continue
        require(actions == upper and ok == (tag == "素数成功"), "未达到指定极值")
        tick = (20*k+8)*count**2 + (20*k+12)*count + 6
        print(tag, "标记" if marked else "普通", "K", k, "N", count,
              "i", i, "x", x, "a", a, "t", j, "动作", actions,
              "余数检查", compare, "每动写满", b*actions,
              "固定核动作合计", actions*tick, "V", cm(b, 0))
        return
    raise AssertionError("未命中")


def main():
    u = 2**31+3
    p = u * 2**33+1
    n = 2**64+1
    require(p == 18446744099479355393 and p < 2**66, "素数参数错误")
    a = next(i for i in range(2, 100) if pow(i, (p-1)//2, p) == p-1)
    require(n % 274177 == 0, "合数参数错误")
    print("负根", a, "合数因子", 274177, "奇部链", calls(u))
    for k, marked in ((32, False), (32, True), (16384, True)):
        pick(p, u, 33, k, marked, "素数成功", 33, calls(u)+32)
        pick(p, u, 33, k, marked, "素数最迟失败", 32, calls(u)+31)
        pick(n, 1, 64, k, marked, "合数最迟失败", -1, 63)


if __name__ == "__main__":
    main()
