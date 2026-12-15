"""补测上轮射影的完整拒绝首停，核对旧样例的两项输出及本轮的原始精确阶。"""
from lucas_ray_check import Ray, Limited, Fuel, bits, data
from lucas_ray_math import dickson
from lucas_span_projection import Ledger, examples
from lucas_span_check import field


def run():
    n, y, good, _ = data(8)
    assert good
    b = n.bit_length()
    for w in ([0], bits(0, b), bits(y, b)):
        cold = Ray()
        ans = cold.execute("single", bits(n), w)
        assert ans == (w == bits(y, b))
        t = cold.report()[-1]
        try:
            Limited(t-1).execute("single", bits(n), w)
        except Fuel:
            pass
        else:
            raise AssertionError("旧射影提前停机")
        check = Limited(t)
        assert check.execute("single", bits(n), w) == ans and check.fuel == 0
        print("旧射影", len(w), ans, t, cold.failure, flush=True)
    x = -pow(13, -1, n) % n
    z = 36**8
    v = z+1
    factors = [2, 3]
    i = 2
    while i*i <= v:
        if v % i == 0:
            factors.append(i)
        while v % i == 0:
            v //= i
        i += 1
    if v > 1:
        factors.append(v)
    assert dickson(x, n+1, n) == 2
    assert all(dickson(x, (n+1)//p, n) != 2 for p in factors)
    period = next(i for i in range(1, 17) if pow(36, i, z+1) in (1, z))
    print("起点、字段、阶因子、精确阶、迹周期", x, field(8, (0, 0), n), factors, n+1, period)
    for n in examples():
        e, m = Ledger(n, inner=False).choose()
        d = 36**n.bit_length()
        raw = dickson(4, d, n)
        projected = dickson(4, e*d, n)
        assert raw != projected
        assert dickson(raw, m, n) != 2 and dickson(projected, m, n) == 2
        print(n.bit_length(), "整模结果不同，短返回只接受投影终点")


if __name__ == "__main__":
    run()
