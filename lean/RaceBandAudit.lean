import RaceBandResidue

/-! 固定范围的回归与公理核查。 -/
namespace BitRace.PlusTrace.Band.Audit
open Route
#print axioms keepPlus
#print axioms keepMinus
#print axioms narrow
#print axioms locate
#print axioms single
#print axioms criterionWide
#print axioms Minus.locate
#print axioms Minus.caught
#print axioms Minus.good
#print axioms Minus.forcesMinus
#print axioms Minus.sound
#print axioms plus_iff
#print axioms minus_iff
#print axioms both_iff
#print axioms same
#print axioms late
#print axioms overLimit
#print axioms Residue.run
#print axioms Residue.backend
#guard (List.range 4096).all fun n => both n == decide n.Prime
#guard (List.range 512).all fun n =>
  (n.bits.reverse.foldl Residue.nextR (Residue.reduce 0)).val == n%24

def wrong (n : ℕ) : Bool :=
  if n ≤ 2 || n%2=0 || decide n.Prime then false else
  let k := (n+1)/4
  let s := ones (k-1).bits
  let u := k / 2^s
  if n%4=3 then plus n s u 1 else minus n s u 1

/- 强制使用窄窗口会放过这两项。 -/
#guard 3827 = 43*89 ∧ 3277 = 29*113
#guard wrong 3827 && wrong 3277 && !(both 3827) && !(both 3277)
#guard span 2 957 = 8 ∧ span 2 819 = 8
#guard window 3827 4 957 8 && !(small 3827 4 8)
#guard proper 3277 (4*7+1)
#eval [151,193,257,307,443,641,1009,1021,1031,65537].map fun n =>
  let k := (n+1)/4
  let s := ones (k-1).bits
  let u := k / 2^s
  (n,s+2,u,span (s+2) u,both n)
end BitRace.PlusTrace.Band.Audit
