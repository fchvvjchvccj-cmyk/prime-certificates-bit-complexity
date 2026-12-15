"""四坐标外部字段逐位往返，独立检查固定顶部宽度、换基与步界。"""
from pathlib import Path
from plus_check import data
from ray_check import check
from ray_four import price


def convert(m, field):
    h, n = data(m)
    L, odd = divmod(m, 2)
    width, top = 4*L, 7+8*odd
    B, c = 1 << width, 3*4**odd
    assert h == c*B and 4*width+top == n.bit_length()
    stream = iter(field)

    def read(k):
        value = 0
        for i in range(k):
            bit = next(stream, None)
            if bit not in ("0", "1"):
                raise ValueError
            value |= int(bit) << i
        return value

    block = [read(width) for _ in range(4)]
    extra = read(top)
    if next(stream, None) is not None:
        raise ValueError
    value = sum(v*B**i for i, v in enumerate(block))+extra*B**4
    if value >= n:
        raise ValueError
    digits = []
    for i in range(3):
        extra, carry = divmod(extra, c)
        for j in range(3, i, -1):
            block[j], carry = divmod(carry*B+block[j], c)
        digits.append(block[i]+B*carry)
    digits.append(block[3]+B*extra)
    assert max(digits) < h and sum(v*h**i for i, v in enumerate(digits)) == value

    # 只用四个数位重建低位在前的固定长度字段，顶部保留前导零。
    block = [v % B for v in digits]
    extra = digits[3]//B
    for i in range(2, -1, -1):
        carry = digits[i]//B
        for j in range(i+1, 4):
            carry, block[j] = divmod(block[j]*c+carry, B)
        extra = extra*c+carry
        assert extra < 1 << top
    result = "".join(str((v >> i) & 1) for v in block for i in range(width))
    result += "".join(str((extra >> i) & 1) for i in range(top))
    assert result == field
    return result


def run(m):
    _, n = data(m)
    b = n.bit_length()
    for i in (1, 2):
        field = Path(f"checkpoints/field-{m}-{i}").read_text()
        j = 2*m if i == 1 else 0
        assert check(n, convert(m, field), j)
        truncated = field[:16*(m//2)+11].ljust(b, "0")
        old = check(n, truncated, j)
        if m == 417:
            assert not old
        print(m, i, b, b-16*(m//2), int(field[::-1], 2).bit_length(), old)
    for v in (0, 1, n-1):
        convert(m, format(v, f"0{b}b")[::-1])
    for bad in (field[:-1], field+"0", field[:-1]+"?", bin(n)[2:][::-1]):
        try:
            convert(m, bad)
        except ValueError:
            continue
        raise AssertionError("错误字段未被拒绝")
    for t, e in [(4*m, 0), (6*m, 0), (8*m-3, 0), (4*m-3, 1), (2*m-3, 1)]:
        passes = 6+12+2*(3+2+1+3)+8+12+8+t*(m//2+10)
        assert 4*(80*(m//2)+1)*passes+2*b+3+e == price(m, t, e)
    print("含自验、独验", price(m, 8*m-3, 0), price(m, 2*m-3, 1))


if __name__ == "__main__":
    for m in (10, 12, 13, 26, 417):
        run(m)
