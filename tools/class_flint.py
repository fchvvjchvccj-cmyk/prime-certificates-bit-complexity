"""Optional FLINT search and reproducible local-prime and adversarial examples."""
from math import comb
import json

if __package__:
    from .class_race import (ticket, fence, inspect, power_two_local, verify, value)
else:
    from class_race import (ticket, fence, inspect, power_two_local, verify, value)


def polynomial(n, f, a, j):
    from flint import fmpz_mat
    r = (n-1)//f
    if f*r+1 != n:
        raise ValueError("no integral center")
    scale = 1 << (a*(1+j))
    rows = []
    for i in range(17):
        w = n**max(0,8-i)
        # n^(8-k) (X-r)^k X^(i-k), followed by X -> scale*X.
        k = min(i,8)
        row = [0]*17
        for t in range(k+1):
            row[t+i-k] = comb(k,t)*(-r)**(k-t)*w*scale**(t+i-k)
        for t in range(i-1,-1,-1):
            q = (row[t]+rows[t][t]//2)//rows[t][t]
            if q:
                for col in range(t+1):
                    row[col] -= q*rows[t][col]
        rows.append(row)
    basis = fmpz_mat(rows).lll(delta=0.91)
    for s in range(17):
        coeff = tuple(int(basis[s,i])//scale**i for i in range(17))
        if ticket(n,f,a,j,coeff):
            return coeff
    raise ArithmeticError("basis search failed the exact integer check")


def initial(n,f):
    # Independent local baseline only. Its large power is still charged.
    for base in range(2,100):
        root = pow(base,(n-1)//f,n)
        if power_two_local(n,f,root):
            return root
    raise ArithmeticError("no local witness found")


def examples():
    f = 1 << 288
    n = f*((1 << 735)+353)+1
    p,q = f*((1 << 211)+175)+1, f*((1 << 235)+455)+1
    x,y = initial(p,f),initial(q,f)
    root = x+p*((y-x)*pow(p,-1,q)%q)
    yield n,f,initial(n,f),None
    yield p*q,f,root,p


def demonstrate(n,f,root,expected):
    a = (n.bit_length()+63)//64
    if not power_two_local(n,f,root):
        raise ArithmeticError("local order failure")
    rows = []
    hits = []
    for j in range(14):
        poly = polynomial(n,f,a,j)
        samples = fence(poly,1 << (j*a),1 << ((j+1)*a))
        factor = inspect(n,f,a,j,poly,samples)
        if factor is not None:
            hits.append((j,factor))
        rows.append((poly,samples))
    ok = verify(n,f,root,rows)
    if ok != (expected is None) or hits != ([] if expected is None else [(13,expected)]):
        raise ArithmeticError("unexpected verification outcome")
    return dict(bits=n.bit_length(),local=True,accepted=ok,points=sum(len(s) for _,s in rows),
                largest=max(len(s) for _,s in rows),integer_hits=sum(
                    value(poly,x)==0 for poly,s in rows for x in s),
                factors=[(j,z.bit_length()) for j,z in hits])


if __name__ == "__main__":
    for item in examples():
        print(json.dumps(demonstrate(*item)),flush=True)
