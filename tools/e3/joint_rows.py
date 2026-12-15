"""剩余行的新约束。按旧检查器的行尾追加，保留既有证书的解释。"""
import slant_cover as sc
import slant_verify as chk
from slant_cover import F,vec,m,n,b,g,k,H,K,L,h,J,eta,M,ordx,ordl
from functools import lru_cache
old=sc.base
original=chk.values

@lru_cache(512)
def extra(p,slant):
    u,v,t=p
    B=7-t
    c=B-1
    A=1+u
    f=1+A+v
    d=J-h
    rows=old(p,slant).copy()
    for i,s,y,Z,w,r,a in [(m,b,k,H,v,ordx,ordl),(n,g,1-k,H+B-f-B*k,B-f-1-A,h-ordx,1-J-ordl)]:
        F0=A+w
        R=Z-F0*r-c*(h-r)-(F0+1)*a
        D=i+s-h
        z=y-a-h+r
        rows.append(Z-u*M-(1+F0)*y-s*(F(52,100)+F(17,100)*(f-F(9,4))))
        rows.append(Z+M+(c-A-(v if i==m else 1))*s-L/2)
        rows.extend([R+c*h-L/2+M,R+c*h-L/2+D,R+M+d-B*z,R+D-B*z,
                     R+M-F0*d,R+D-(1+F0)*d])
    return rows

def values(p,slant,x):
    out,sides=original(p,slant,x)
    u,v,t=p
    q,_,_,_,_,_,_,_,l,h0,j,_,m0,_,_=x
    c=6-t
    for i,s,y,Z,w,r,a in sides:
        rem=Z-(1+u+w)*r-(2+u+w)*a
        out.append(Z-u*m0-y*(2+u+w)-s*(F(11,80)+F(17,100)*(2+u+v)))
        out.append(Z+m0+(c-1-u-min(1,w))*s-l/2)
        out.extend([rem+c*r-l/2+m0,rem+(c*r-l/2)+i+s-h0,
            rem+(h0-r)-(1+c)*(y-a)+m0+j-h0,rem-(1+c)*(y-a)+i+s-r,
            rem-c*(h0-r)+m0-(1+u+w)*(j-h0),
            rem-c*(h0-r)+i+s-j-(1+u+w)*(j-h0)])
    return out,sides

sc.base=extra
chk.values=values
if __name__=='__main__':
    import sys
    for d in [20,25,50,75,100]:
        u=F(int(sys.argv[1]),100)
        for v0 in ([35] if len(sys.argv)==2 else range(0,101,5)):
            v=F(v0,100)
            e=F(d,1000)
            if (v<F(1,2) and v+2*u>1+e) or (v>=F(1,2) and v+2*u*u>1+(1+u)*e):continue
            p=(u,v,-e)
            try:
                sc.witness(p,3*u+v>=1+e)
            except AssertionError as err:
                x=err.args[0][-1]
                print('待查',*p,[round(float((a/x[0]).numerator)/float((a/x[0]).denominator),4) for a in x],flush=True)
                break
        else:print('通过',u,d,flush=True)
