"""查找原七十九行的困难点。失败候选须用连续驻点另验。"""
from joint_fast import fast,sc,F,fl
from sys import argv
for d in map(int,argv[1:]):
    for u,v in [(33,35),(41,50),(25,50),(38,42),(35,50),(40,35),(45,27),(30,50),(30,42),(28,45),(36,40),(40,45),(45,50),(41,38),(40,40),(37,35),(42,32),(39,40),(34,47),(36,45),(33,50),(31,46),(35,39)]:
        if v<50 and 2*u+v>100+d:continue
        p=F(u,100),F(v,100),F(-d,100)
        sl=3*u+v>=100+d
        try:
            tr,y=fast(p,sl)
            rows=sc.forms(p,sl,tr)
            print(d,u,v,fl(-max(sum((rows[i]*a for i,a in y),sc.vec(0)))),flush=True)
        except AssertionError as err:
            print('待查',d,u,v,[round(fl(a),7) for a in err.args[0][-1]],flush=True)
