"""第 39 轮。四面体上插值对偶权重，逐个核验三次齐次系数。"""
from flint import fmpq as F, fmpq_mat
import json
from itertools import combinations_with_replacement as comb
from functools import lru_cache
from pathlib import Path
import sys
class V(tuple):
 def __add__(s,t):return V(map(sum,zip(s,vec(t))))
 __radd__=__add__
 def __mul__(s,t):return V(a*t for a in s)
 __rmul__=__mul__
 def __neg__(s):return s*(-1)
 def __sub__(s,t):return s+(-t)
 def __rsub__(s,t):return -s+t
 def __truediv__(s,t):return s*(F(1)/t)
def vec(x):return x if isinstance(x,V) else V([F(x)]+[F(0)]*N)

N=14
m,n,b,g,k,H,K,L,h,J,eta,M,ordx,ordl=[V(F(i==j) for i in range(-1,N)) for j in range(N)]
scale=[1,4,4,1,1,1,3,3,12,1,1,1,4,1,1]

def solve(rows):
 # 以首列归一化，求最大公共松弛。返回的对偶另行验算。
 mat=[[r[0]]+[r[i]*scale[i]-r[0] for i in range(1,N+1)]+[F(1)] for r in rows]
 mat.append([F(0)]*(N+1)+[F(1)])
 ind=list(range(N+1))
 bas=list(range(N+1,N+1+len(rows)))
 def pivot(i,j):
  r=mat[i]
  a=-r[j]
  r[j]=-1
  r=[v/a for v in r]
  for k,row in enumerate(mat):
   if i!=k and row[j]:
    b=row[j]
    row[j]=0
    mat[k]=[x+b*y for x,y in zip(row,r)]
  mat[i]=r
  bas[i],ind[j-1]=ind[j-1],bas[i]
 i=min(range(len(rows)),key=lambda i:mat[i][0])
 if mat[i][0]<0:pivot(i,N+1)
 while True:
  js=[j for j in range(1,N+2) if mat[-1][j]<0]
  if not js:break
  j=min(js,key=lambda j:ind[j-1])
  i=min((i for i in range(len(rows)) if mat[i][j]<0),key=lambda i:(-mat[i][0]/mat[i][j],bas[i]))
  pivot(i,j)
 w={i-N-1:x for i,x in zip(ind,mat[-1][1:]) if i>N and x}
 assert all(x>0 for x in w.values())
 X=[mat[bas.index(i)][0] if i in bas else F(0) for i in range(N)]
 return w,[1-sum(X)]+[x*s for x,s in zip(X,scale[1:])],mat[-1][0]

@lru_cache(512)
def base(P,slant):
 u,v,t=P
 B=7-t;c=B-1;w=2-2*u-v-t;W=1+w;A=1+u;D=A+w;f=1+A+v;G=B-f
 d=c-1-D
 H2=H+G-k*B
 p=m+n-1-eta+b+g
 rows=[vec(1),H-u*M-f*k,M+1-m-b,M+1-n-g,K-2*u*M,
  2*M*(D-u)+K+D*(K+d*J+(c-d)*h-L),K-(m+n-1)*u-A*(b+g),
  1-k,1-b,1-g,1-eta,1-J,J-eta-h,h-b-g,K-D,K-A*eta-p*u,
  H+H2-K-f,K+G-H-H2,L/2-b*c,L/2-g*c,H-A-v,H2-A-W,1-(n-m-b+g),1+(n-m-b+g),
  A*K+u*d*J-W*eta+(u*(c-d)-W)*h-u*L,K+d*J+(c-d)*h+p+eta-L,
  u*L-(2*A-D/2)*(K-D)-2*A*A if slant else u*L-(2*A-D/2)*K,
  A*(K-D*J)-u*d*h,2*(p+K-A*eta)+c*eta-L,
  m+H-b*A-(m+1+b-g-n)/2*v-L/2+b*c,H-k*B+1,H-b*A-m*u,
  n+H2-g*A-(n+1+g-b-m)/2-L/2+g*c,H2-(1-k)*B+1,H2-g*A-n*u]
 rows.extend([ordx-b,h-ordx-g,1-J-ordl])
 for i,s,Z,r,y,l0,al in [(m,b,H,v,k,ordx,ordl),(n,g,H2,W,1-k,h-ordx,1-J-ordl)]:
  l=i+s-M
  rows.extend([l,Z-u*M-(y-l)*B-(1+A+r)*l,Z-u*M-(y-l)*B-(A+r)*l-s,Z-u*M-(1+A+r)*y-s+l,Z-u*M-(y-l)*B-(1+A+r)*l-s,Z+M-c*(b+g-s)-(A+r)*s])
  d0=J+al
  rows.extend([A*(Z-(A+r)*d0)-u*(c-A-r)*(h-l0),Z-(A+r)*l0+i+s-l0-(y-al)*B,
               Z-(A+r)*l0-(1+A+r)*al+i+s-l0-L/2+c*l0,
               Z-(A+r)*l0-(1+A+r)*al+M-L/2+c*l0,
               d0-h-al])
 rows.extend([H-u*M-(f+1)*k+m-M, H2-u*M-(G+F(1,2))*(1-k)+n-M])
 rows.append(p+eta-2*M)
 return rows

def forms(P,slant,trial):
 rows=base(P,slant).copy()
 u,v,t=P
 B=7-t;c=B-1;A=1+u;f=1+A+v
 for side,z,T,R in trial:
  assert side in (0,1)
  if side:
   i,r,hh,kk,bb=n,3-2*u-v-t,H+B-f-k*B,1-k,g
  else:
   i,r,hh,kk,bb=m,v,H,k,b
  assert 0<T<min(1,z) and 0<=R<z
  rows.append(-(z*(hh-bb*A-i*u-r)-(u*z*z+i*r)/2+T*(1+A+r)*(i+z)-B*(i+1)*T*T/2-kk*B*((1+z)*T-T*T)+R*(A*(i+z)-L/2+bb*c)-c*R*R/2))
 return rows

@lru_cache(None)
def witness(P,slant):
 u,v,t=P
 B=7-t;c=B-1;A=1+u;f=1+A+v
 trial=[]
 for step in range(18):
  rows=forms(P,slant,trial)
  y,x,a=solve(rows)
  if a>0 and step>=12:break
  more=[]
  r,m0,n0,b0,g0,k0,H0,_,Y=x[:9]
  for side in (0,1):
   if side:
    i,l,e,z0,V0,F0=n0,g0,r-k0,H0+(B-f)*r-k0*B,3-2*u-v-t,B-f
   else:
    i,l,e,z0,V0,F0=m0,b0,k0,H0,v,f
   for j in range(1,81,2):
    z=F(j,8)
    T=(F0*(i+z*r)-e*B*(1+z))/max(F(1,100000),B*(i+r-2*e))
    R=(A*(i+z*r)-Y/2+l*c)/max(F(1,100000),c*r)
    T=min(min(z,1)-F(1,100),max(F(1,100),F((100*T+F(1,2)).floor(),100)))
    R=min(z-F(1,100),max(F(0),F((100*R+F(1,2)).floor(),100)))
    gain=z*(z0-l*A-i*u-r*V0)-(r*u*z*z+i*V0)/2+T*F0*(i+r*z)-B*(i+r)*T*T/2-e*B*((1+z)*T-T*T)+R*(A*(i+r*z)-Y/2+l*c)-c*r*R*R/2
    more.append((gain,(side,z,T,R)))
  if max(more)[0]<=a*F(6,5):break
  trial.extend(p for _,p in sorted(more,reverse=True)[0:18:6] if p not in trial)
 assert a>0,(P,slant,a,x)
 return tuple(trial),tuple(y.items())

def avg(P,Q):return tuple((x+y)/2 for x,y in zip(P,Q))
# 二次多项式由四个顶点和六个中点的值唯一确定。
pairs=list(comb(range(4),2))
nodes=[tuple(F(i==j) for j in range(1,4)) for i in range(4)]
def matrix(S):
 def mon(P):
  a=(F(1),)+P
  return [a[i]*a[j] for i,j in pairs]
 return fmpq_mat([mon(avg(S[j],S[k])) for j,k in pairs])
inv=matrix(nodes).inv()

@lru_cache(4096)
def combo(P,slant):
 trial,y=witness(P,slant)
 assert all(a>=0 for _,a in y)
 data=[]
 for j,k0 in pairs:
  rows=forms(avg(nodes[j],nodes[k0]),slant,trial)
  data.append(list(sum((rows[l]*a for l,a in y),vec(0))))
 return inv*fmpq_mat(data)

def proof(S,slant):
 table={}
 B=matrix(S)
 for i,P in enumerate(S):
  Q=(B*combo(P,slant)).tolist()
  for (j,k0),row in zip(pairs,Q):
   table[i,j,k0]=V(row)
  for j,k0 in pairs:
   if j!=k0:
    table[i,j,k0]=2*table[i,j,k0]-(table[i,j,j]+table[i,k0,k0])/2
 scores=[]
 for i,j,l in comb(range(4),3):
  bound=max(table[i,j,l]+table[j,i,l]+table[l,i,j])
  if bound>=0:return False
  scores.append(-bound/3)
 return min(scores)

def child(S):
 i,j=max(comb(range(4),2),key=lambda ij:sum((a-b)**2 for a,b in zip(S[ij[0]],S[ij[1]])))
 for l in (i,j):
  sub=list(S);sub[l]=avg(S[i],S[j])
  yield sub

def walk(S,slant,path):
 global minimum
 score=proof(S,slant)
 if score:
  minimum=min(minimum,score)
  leaves.append(path)
  if len(leaves)%100==0:print('已核验',len(leaves),len(path),path,flush=True)
  return
 assert len(path)<48
 for i,sub in enumerate(child(S)):
  walk(sub,slant,path+str(i))

def descend(S,path):
 for bit in path:
  S=list(child(S))[int(bit)]
 return S

def point(a,b,c):return tuple(F(x,96) for x in (a,b,c))
def start(index):
 O=point(24,0,0)
 a,b0,c0=point(32,0,0),point(24,24,0),point(24,0,24)
 X,Y,Z=point(48,0,0),point(24,48,0),point(24,0,48)
 cells=[[Y,point(50,48,0),point(24,87,0),point(24,48,39)],
        [O,a,b0,c0],[a,b0,c0,Z],[a,b0,Y,Z],[a,X,Y,Z]]
 S=cells[index//32]
 slant=index//32!=1
 for bit in format(index%32,'05b'):
  S=list(child(S))[int(bit)]
 return S,slant

if __name__=='__main__':
 index=int(sys.argv[1])
 assert 0<=index<160
 S,slant=start(index)
 leaves=[]
 minimum=F(1)
 walk(S,slant,'')
 dest=Path(f'checkpoints/extra-{index}.json')
 temp=dest.with_suffix('.tmp')
 # 同时保存对偶证书，使复核不必再次运行线性规划。
 cert=[]
 for P in sorted({P for path in leaves for P in descend(S,path)}):
  trial,weights=witness(P,slant)
  cert.append([[str(x) for x in P],[[str(x) for x in w] for w in trial],[[i,str(a)] for i,a in weights]])
 temp.write_text(json.dumps([leaves,str(minimum),cert]))
 temp.replace(dest)
 print('已完成',index,len(leaves),minimum,witness.cache_info(),flush=True)
