import RaceJacobiHardCost

/-! 定理依赖与有限交叉检查。只在参照值中使用 Mathlib 的雅可比定义。 -/

namespace PrefixAudit
open BitRace.PlusTrace

#print axioms Prefix.gate
#print axioms Prefix.correct
#print axioms Prefix.bracket
#print axioms Prefix.pick_good
#print axioms Prefix.pick_cost
#print axioms Route.run
#print axioms Route.shape
#print axioms Route.exact_branch
#print axioms Route.all_iff
#print axioms Route.Backend.accept
#print axioms Route.Backend.full
#print axioms Route.Backend.mass
#print axioms Route.Backend.verify
#print axioms Route.Backend.generate
#print axioms Route.Backend.frozen
#print axioms Strip.jacobi
#print axioms Strip.run
#print axioms Strip.supply
#print axioms Strip.reached
#print axioms Strip.necessary
#print axioms Strip.tooSlow
#print axioms Strip.fused
#print axioms Strip.bypass
#print axioms Strip.supply23
#print axioms Strip.Hard.first
#print axioms Strip.Hard.lower
#print axioms Strip.Hard.fast
#print axioms Strip.Hard.tailCost

#guard [8,9,13,17,21,25].all fun n => Route.decideAll n == decide n.Prime
#guard (List.range 512).all fun n =>
  if n.size < 4 || Route.usePlus n.bits then Route.decideAll n == decide n.Prime else true
#guard (List.range 40).all fun i =>
  let n := 2*i+1
  (List.range (n+1)).all fun x => Prefix.symbol n x == jacobiSym x n
#guard (List.range 4096).all fun n =>
  if n%4=3 && decide n.Prime then
    let t := (Prefix.pick n).1
    jacobiSym t n == -1 && jacobiSym ((t-1 : ℕ):ℤ) n == 1
  else true
#eval [7,15,23,31,71,127,151,511,2047,8191].map fun n =>
  (n,Route.usePlus n.bits,Prefix.locate n,Prefix.pick n)

end PrefixAudit
