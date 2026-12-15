"""从 n 和公开窗口独立构造格，逐行精确检验并处理公共分量。"""
from pathlib import Path
from math import comb,isqrt
from time import monotonic
from resource import getrusage,RUSAGE_SELF
import sys,json
from flint import fmpz_mat,fmpz_poly,fmpz_mpoly_ctx
from lift_grid import read,split
ctx=fmpz_mpoly_ctx.get(('x','y'))
x,y=ctx.gens()
def basis(C,P,t,d,h,a):
    # 在未加权系数格上作居中三角消元，保留完整整格。
    z=pow(P,-1,C**a)
    B=x*y+z*(x+y-t)
    rows=[]
    for i in range(d+1):
        for w in range(h+1):
            m=min(i,w)
            pol=(x+z)**(i-m)*y**(w-m)*B**m*C**max(a-i-m,0)
            row=[0]*((d+1)*(h+1))
            for (u,v),c in pol.to_dict().items():
                row[int(u)*(h+1)+int(v)]=int(c)
            n=len(rows)
            assert row[n]==C**max(a-i-m,0) and not any(row[n+1:])
            for j in range(n-1,-1,-1):
                if row[j]==0:
                    continue
                q=(row[j]+rows[j][j]//2)//rows[j][j]
                if q:
                    for b in range(j+1):
                        row[b]-=q*rows[j][b]
            rows.append(row)
    return rows
def eligible(vec,rows):
    v=vec[:]
    for j in range(len(vec)-1,-1,-1):
        q,r=divmod(v[j],rows[j][j])
        if r:
            return False
        if q:
            for b in range(j+1):
                v[b]-=q*rows[j][b]
    return not any(v)
def roots(f):
    assert f and f.degrees()[1]==0
    return [int(t) for t,_ in fmpz_poly([int(f[(j,0)]) for j in range(int(f.degrees()[0])+1)]).roots()]
def scan(n,a,b,d,h,power):
    P,C,t=read(n)
    j=P.bit_length()-1
    X,Y=1<<b,1<<(j+j//64-2*a)
    threshold=(P<<a)**power
    rows=basis(C,P,t,d,h,power)
    weights=[X**i*Y**w for i in range(d+1) for w in range(h+1)]
    mat=fmpz_mat([[v*u for v,u in zip(row,weights)] for row in rows])
    start=monotonic()
    red=mat.lll(delta=0.76,eta=0.501,gram='approx')
    elapsed=monotonic()-start
    out=[]
    heights=[]
    for row in red.tolist():
        height=sum(abs(int(v)) for v in row)
        if not 0<height<threshold:
            continue
        vec=[int(v)//w for v,w in zip(row,weights)]
        assert all(v*w==z for v,w,z in zip(vec,weights,row)) and eligible(vec,rows)
        out.append(ctx.from_dict({divmod(i,h+1):v for i,v in enumerate(vec) if v}))
        heights.append(height)
    result=dict(dim=len(rows),lll=elapsed,rss=getrusage(RUSAGE_SELF).ru_maxrss,rows=len(out),heights=heights,a=a,b=b)
    if not out:
        result.update(status='无合格向量')
        return result
    g=out[0]
    for r in out[1:]:
        g=g.gcd(r)
        if g.is_constant():
            break
    result.update(common=list(map(int,g.degrees())),status='公共曲线' if not g.is_constant() else '无公共曲线')
    # 任意一个非零结式即已覆盖全部解。为零时保留公共因子记录。
    xs=set()
    for r in out[1:]:
        f=out[0].resultant(r,'y')
        if f and (out[0].degrees()[1]>0 or r.degrees()[1]>0):
            xs.update(roots(f))
            result.update(res=int(f.degrees()[0]))
            break
    if not g.is_constant():
        result['factors']=[(list(map(int,v.degrees())),int(m)) for v,m in g.factor()[1]]
    if is_vertical:=any(not f.degrees()[1] for f in out):
        xs.update(roots(next(f for f in out if not f.degrees()[1])))
    found=[]
    for k in xs:
        if not 1<<a<=k<X:
            continue
        e=1+P*k
        if C%e:
            continue
        pair=split(n,P*e)
        if pair:
            r,s=[(v-1)//(P*e) for v in pair]
            l=(r+s-1)//P
            assert 0<l<=Y and all(not f(k,l) for f in out)
            found.append([k,l,r,s,*pair])
    result.update(candidates=len(xs),found=found)
    return result
def trial(i,a,d,h,power):
    n=int(Path('checkpoints',str(i)+'.n').read_text())
    P,C,t=read(n)
    j=P.bit_length()-1
    assert (2*n)**2<=P**13 and j>=192
    b=min((j+j//64)//2+1,a+j//192)
    key=f'{i}-{a}-{d}-{h}-{power}'
    path=Path('checkpoints',key+'.json')
    if not path.exists():
        r=scan(n,a,b,d,h,power)
        tmp=path.with_suffix('.tmp')
        tmp.write_text(json.dumps(r))
        tmp.replace(path)
    r=json.loads(path.read_text())
    print(key,r['dim'],round(r['lll'],3),r['rss'],r['rows'],r.get('common'),r.get('res'),r.get('candidates'),len(r.get('found',[])),flush=True)
    return r
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    i,a,d,h,power=map(int,sys.argv[1:])
    trial(i,a,d,h,power)
