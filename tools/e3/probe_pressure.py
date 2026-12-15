"""抽出固定投影菜单的可行压力点，仅作界限诊断。"""
from slant_cover import F,witness
import sys
if sys.argv[1]=="first":
    rows=[(-924,889,949,1321),(692,-604,-740,475),(-840,716,951,1323)]
    u,v=F(48,100),F(54,100)
    for d in [F(1,50),F(1,20),F(1,10)]:
        score=[a+b*u+c*v-e*d for a,b,c,e in rows]
        assert max(score)<0 and v<=3+d-2*u-v and 2+d-2*u-v>=0
        print(d,u,v,*score)
    raise SystemExit
i=int(sys.argv[1])
for e in (10,20,100):
    for v in range(0,105,5):
        u=F(i,100)
        d=F(1,e)
        if 2*u+F(v,100)>2+d:continue
        if v<50 and 2*u+F(v,100)<1+d:pass
        elif v<50 or F(v,100)+2*u*u>1+(1+u)*d:continue
        p=(u,F(v,100),-d)
        try:witness(p,3*u+F(v,100)>=1+d)
        except AssertionError as error:
            print(e,i,v,str(error)[:220],flush=True)
            break
