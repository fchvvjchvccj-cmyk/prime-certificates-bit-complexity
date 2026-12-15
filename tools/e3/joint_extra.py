"""复查低维公共因子。分裂的分支不会被当作空解。"""
from joint_probe import basis,eligible,roots,ctx,x,y,split,read,sys,monotonic,Path,json,fmpz_mat,getrusage,RUSAGE_SELF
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
        for v,_ in g.factor()[1]:
            if v.degrees()[1]==1:
                E=1+P*x
                N=t-x-E**2*y*(1-y)
                D=E+P*E**2*y
                R=v.subs({'y':0})*D+v.derivative('y')*N
                tau=0
                while not R%E:
                    R=R//E
                    tau+=1
                result['pullback']=[tau,list(map(int,R.degrees())),[(list(map(int,b.degrees())),int(i)) for b,i in R.factor()[1]]]
                result['relation']=[(list(map(int,key)),int(val)) for key,val in v.to_dict().items()]
            if not v.degrees()[1]:
                xs.update(roots(v))
    if any(not f.degrees()[1] for f in out):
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
    key=f'component-{i}-{a}-{d}-{h}-{power}'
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
