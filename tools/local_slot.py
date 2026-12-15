"""Check half-width convolution slots by a fixed low-limb inverse and two carries."""
from math import gcd

from .packed_race import folded,perm


def price(k,cols):
    if k < 1 or cols < 1:
        raise ValueError("positive column dimensions required")
    return (12*k+8)*cols+4


def equal(x,y,n,A,k,cols):
    """Compares valid little-endian three-track rows (x,y,n), marked at 0."""
    B = 1<<k
    D = B**cols
    if (k<=0 or cols<=0 or not 1<=n<D or n%2==0 or not 0<=2*A<B or
            not 0<=x<=A*n or not 0<=y<=A*n or x>=D or y>=D):
        raise ValueError("outside proved domain")
    mask = B-1
    left = right = 0
    same = True
    for j in range(cols):
        a,b,d = x&mask,y&mask,n&mask
        if j==0:
            q = (a+A*d-b)*pow(d,-1,B)&mask
        left,u = divmod(left+a+A*d,B)
        right,v = divmod(right+b+q*d,B)
        same = same and u==v
        x,y,n = x>>k,y>>k,n>>k
    return same and left==right


def compare_slots(n,h,x,a,k,cols,anchor=0):
    """Exact on the half-width domain. Returns the tested shift, not primality."""
    if (n<=1 or n%2==0 or h<2 or len(x)!=h or gcd(n,h)!=1 or gcd(a,h)!=1
            or not 0<=anchor<h):
        raise ValueError("invalid shift")
    U = h << ((n.bit_length()+1)//2)
    if any(t<0 or t>2*U for t in x) or sum(x)!=h*U:
        raise ValueError("bad bias or total")
    c = folded(x,perm(h,a,x),(h*(2*U)**2+1).bit_length())
    A = 8*h**3
    if (A*n).bit_length()>k*cols:
        raise ValueError("more columns needed")
    return all(equal(v,c[anchor],n,A,k,cols) for i,v in enumerate(c) if i!=anchor)


if __name__ == "__main__":
    for h in (5,7,11,13,17,19,23,26):
        A = 8*h**3
        print(h,A,(2*A).bit_length(),(h-1)*price(16384,9))
