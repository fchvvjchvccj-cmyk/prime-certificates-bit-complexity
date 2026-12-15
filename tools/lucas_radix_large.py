"""大例只在数据盘物化。按公开参数重建字段和独立内核检查入口。"""
from lucas_radix import execute,params,compare
from lucas_sparse import bound

k=532
n,j,a,c=params(k,False)
l=k-2*j
h=next(i for i in range(1,k) if bound(j,l,i))
(x,),_,_=execute(k,False,"I")
assert execute(k,False,"H")[0]==(x,)
assert execute(k,False,"J",(x,))[0]==(x,)
print(k,n.bit_length(),j,l,h)
terms=[0,1]
proof=["  have e0 : LucasSparseWalk.term (-197) 0 1 0=0 := rfl",
       "  have e1 : LucasSparseWalk.term (-197) 0 1 1=1 := rfl"]
for i in range(2,h+1):
    terms.append(3*terms[-2]+197*terms[-1])
    proof.append(f"  have e{i} : LucasSparseWalk.term (-197) 0 1 {i}={terms[i]} := by rw [LucasSparseWalk.term,e{i-2},e{i-1}]; decide")
proof.append("  interval_cases i")
for i in range(1,h+1):
    proof.append(f"  · rw [e{i}]; decide")
body="\n".join(proof)
print(f"""import LucasRadixFence
namespace LucasRadix
set_option exponentiation.threshold 600
set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
theorem bigBound : LucasSparseEnd.Bound {j} {l} {h} := by
  refine ⟨by decide,?_,?_,by decide⟩
  · intro i hi;interval_cases i <;> decide
  intro i hi hi'
{body}

theorem huge : Nat.Prime {n} := by
  apply LucasSparseTrace.sound (k:={k-j-1}) bigBound (by decide) (by decide) (by decide)
    {x}
  decide +kernel
end LucasRadix""",file=open("lean/LucasRadixBig.lean","w",encoding="utf8"))
compare(k,False)
