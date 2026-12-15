"""把构造和恢复隔开。公开文件只写 n，不带分解、隐藏阶或指数。"""
from pathlib import Path
def build(j,k,r,l):
    P=1<<j
    e=1+P*k
    s=1+P*l-r
    assert 1<=r<=s
    return (1+P*e*r)*(1+P*e*s)
def data():
    return [(193,3<<68,3<<51,5),(193,3<<68,3,5+(3<<52)),
            (193,3,7,2),(192,1<<69,1,1),(193,3<<68,1,1)]
if __name__=='__main__':
    for i,args in enumerate(data()):
        path=Path('checkpoints',str(i)+'.n')
        n=build(*args)
        if path.exists():
            assert int(path.read_text())==n
        else:
            path.write_text(str(n))
