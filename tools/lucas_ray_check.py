"""整模独立对照、首停燃料检查和错误证书回归。"""
from math import gcd
from sys import argv
from lucas_ray_stack import Ray, Machine, Stop, bits, count
from lucas_blend_check import oracle


def mul(x, y, n):
    a, c = x
    u, v = y
    return ((a*u-c*v) % n, (a*v+c*u-c*v) % n)


def power(x, k, n):
    out = (1, 0)
    for flag in bin(k)[2:]:
        out = mul(out, out, n)
        if flag == "1":
            out = mul(out, x, n)
    return out


def data(j):
    h = 6**j
    n = h**4+h*h-1
    assert n % 13 in (6, 11)
    a, c = (-4, -3) if n % 13 == 11 else (-1, 3)
    u, v = power((a, c), (n+1)//6, n)
    r, s = power((a, c), h**3+h, n)
    g = gcd(s, n)
    y = r*pow(s, -1, n) % n if g == 1 else 0
    accepted = (u+v) % n == 0
    assert accepted == (sum(power((y, 1), h//6, n)) % n == 0) if g == 1 else not accepted
    return n, y, accepted, g


def row(mode, j, lanes):
    n, y, ok, g = data(j)
    old, fields, gate = oracle(j)
    assert old == n and ok == gate
    proof = {"double": fields, "single": bits(y, n.bit_length()), "bit": [1], "scalar": [1]}[mode]
    for word in (None, proof):
        x = Machine(lanes, True) if mode == "double" else Ray(lanes)
        got = x.run(bits(n), word) if mode == "double" else x.execute(mode, bits(n), word)
        assert got == ok
        assert x.out == (proof if ok and word is None else [])
        assert x.read == n.bit_length()+1+(len(word)+1 if word else 0)
        assert x.halt == 1 and count(x) == x.report()[-1]
        if mode == "single" and word is None:
            assert (g != 1) == (x.failure == "非单位")
        print(mode, j, lanes, "外验" if word else "生成", got, *x.report(),
              getattr(x, "inv_steps", 0), getattr(x, "failure", ""), dict(x.cost), flush=True)


class Fuel(Exception):
    pass


class Limited(Ray):
    # 在每条外带、栈和停止指令前扣一。未到首停的前缀没有返回值。
    def __init__(self, fuel):
        super().__init__()
        self.fuel = fuel

    def spend(self):
        if not self.fuel:
            raise Fuel()
        self.fuel -= 1

    def put(self, stack, bit):
        self.spend()
        super().put(stack, bit)

    def take(self, stack):
        self.spend()
        return super().take(stack)

    def get(self, tape):
        self.spend()
        return super().get(tape)

    def finish(self, ok):
        self.spend()
        super().finish(ok)


def reject():
    n, y, ok, _ = data(8)
    assert ok
    w = bits(y, n.bit_length())
    for word in (w[:-1], w+[0], bits(n, len(w)), bits(n-1, len(w)), bits(0, len(w))):
        assert not Ray().execute("single", bits(n), word)
    for mode in ("single", "bit", "scalar"):
        for bad in (0, 1, 2, 6**8+6**3-1, 6**12+6**6-1, n+1):
            assert not Ray().execute(mode, bits(bad), [1])
        for word in ([], [0], [1, 1]):
            assert not Ray().execute(mode, bits(n), word)
        # 对真正完成验证和拒绝的外验，外验没有写指令。
        for word in ((w if mode == "single" else [1]), [0]):
            machine = Ray()
            yes = machine.execute(mode, bits(n), word)
            t = count(machine)
            assert yes == (word != [0])
            try:
                Limited(t-1).execute(mode, bits(n), word)
            except Fuel:
                pass
            else:
                raise AssertionError("提前停机")
            full = Limited(t)
            assert full.execute(mode, bits(n), word) == yes and full.fuel == 0
    print("外验首停和形状反控通过", flush=True)


def inverse_cases():
    for j in (2, 4, 5, 8):
        n = data(j)[0]
        for value in (0, 1, 2, 3, 19, 88469, n//2, n-1):
            m = Ray()
            m.mount(iter(bits(n)))
            m.raw_input = True
            m.field(2, iter(bits(value, n.bit_length())))
            m.raw_input = False
            try:
                m.invert(2)
            except Stop as exc:
                assert not exc.args[0] and gcd(n, value) != 1
                continue
            m.field(8)
            assert m.out == bits(pow(value, -1, n), n.bit_length())
    print("逆元与非单位通过", flush=True)


if __name__ == "__main__":
    if argv[1] == "reject":
        reject()
    elif argv[1] == "inverse":
        inverse_cases()
    else:
        for j in (2, 5, 8):
            row(argv[1], j, int(argv[2]))
