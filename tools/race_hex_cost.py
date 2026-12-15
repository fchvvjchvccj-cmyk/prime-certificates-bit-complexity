"""单字时钟的条件预算与明确轨道例外集合。无整机算术假设。"""
from race_hex_lattice import factors, gcd

def orbits():
    orbs = []
    for a,b in ((1,0),(3,1),(4,1)):
        z = []
        for _ in range(6):
            z.append((a,b))
            a,b = 2*a-b,a+b
            d = gcd(a,b)
            a,b = a//d,b//d
        orbs.extend(z)
        print(z)
    bad = set()
    for i,(a,b) in enumerate(orbs):
        for c,d in orbs[:i]:
            v = abs(a*d-b*c)
            assert v
            bad.update(factors(v))
    print("bad",sorted(bad))

def clock(b):
    N = (b+16385)//16384
    W = 147459*N+1
    fee = b+W+25+2*b
    print("clock",b,N,W,fee,"cap",288*N,"verify",2*b+W+14+288*N*4*W,
          "q=0.1 sufficient trips",(b*b-25*fee-1)//(100*W),
          "literal one sweep per layer",4*W*(b-8))

if __name__=="__main__":
    orbits()
    clock(2097152)
