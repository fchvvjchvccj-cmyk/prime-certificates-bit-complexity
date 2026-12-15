"""给单片超时的热点再分十六片，按二分路径无损合并。"""
from joint_cover import sc,Path,json,F,start,witness
import sys

def part(i,key):
    root=Path(f'checkpoints/joint-{i}.json')
    if root.exists():return
    def name(s):return Path(f'checkpoints/sub-{i}-{s}.json')
    if key=='join':
        total=[];data={};low=F(1)
        for a in range(16):
            prefix=f'{a:04b}'
            paths,q,cert=json.loads(name(prefix).read_text())
            total.extend(prefix+p for p in paths)
            low=min(low,F(q))
            for p,t,w in cert:
                assert data.setdefault(tuple(p),(p,t,w))==(p,t,w)
        tmp=root.with_suffix('.tmp')
        tmp.write_text(json.dumps([total,str(low),list(data.values())]))
        tmp.replace(root)
        return
    prefix=f'{int(key):04b}'
    file=name(prefix)
    if file.exists():return
    S,slant=start(i)
    S=sc.descend(S,prefix)
    paths=[]
    def rec(T,s):
        val=sc.proof(T,slant)
        if val:
            paths.append(s)
            return val
        assert len(s)<33
        return min(rec(R,s+str(a)) for a,R in enumerate(sc.child(T)))
    low=rec(S,'')
    cert=[]
    for p in sorted({p for path in paths for p in sc.descend(S,path)}):
        t,y=witness(p,slant)
        cert.append([list(map(str,p)),[list(map(str,w)) for w in t],[[j,str(v)] for j,v in y]])
    tmp=file.with_suffix('.tmp')
    tmp.write_text(json.dumps([paths,str(low),cert]))
    tmp.replace(file)
    print(i,key,len(paths),flush=True)

if __name__=='__main__':part(int(sys.argv[1]),sys.argv[2])
