import RaceCoverAuto

/-! 逐项复核一般定理、两个选因子方案和非法因子提示。 -/
namespace BitRace.PlusTrace.Cover.Audit

#print axioms BitRace.PlusTrace.Cover.promote
#print axioms BitRace.PlusTrace.Cover.exactOrder
#print axioms BitRace.PlusTrace.Cover.shortSieve
#print axioms BitRace.PlusTrace.Cover.sound
#print axioms BitRace.PlusTrace.Cover.success
#print axioms BitRace.PlusTrace.Cover.count
#print axioms BitRace.PlusTrace.Cover.excluded_bound
#print axioms BitRace.PlusTrace.Cover.fits
#print axioms BitRace.PlusTrace.Cover.picked
#print axioms BitRace.PlusTrace.Cover.length_bound
#print axioms BitRace.PlusTrace.Cover.rate
#print axioms BitRace.PlusTrace.Cover.full
#print axioms BitRace.PlusTrace.Cover.safe
#print axioms BitRace.PlusTrace.Cover.complete
#print axioms BitRace.PlusTrace.Cover.Matches.accepts
#print axioms BitRace.PlusTrace.Cover.Matches.profit
#print axioms BitRace.PlusTrace.Cover.frozen
#print axioms BitRace.PlusTrace.Cover.calls
#print axioms BitRace.PlusTrace.Cover.same
#print axioms BitRace.PlusTrace.Cover.quick_eq
#print axioms BitRace.PlusTrace.Cover.run_eq
#print axioms BitRace.PlusTrace.Cover.digits
#print axioms BitRace.PlusTrace.Cover.sequential
#print axioms BitRace.PlusTrace.Cover.primes
#print axioms BitRace.PlusTrace.Cover.need
#print axioms BitRace.PlusTrace.Cover.trial
#print axioms BitRace.PlusTrace.Cover.composites
#print axioms BitRace.PlusTrace.Cover.valid_iff
#print axioms BitRace.PlusTrace.Cover.certified
#print axioms BitRace.PlusTrace.Cover.hintSafe
#print axioms BitRace.PlusTrace.Cover.hintRate
#print axioms BitRace.PlusTrace.Cover.auto_safe
#print axioms BitRace.PlusTrace.Cover.auto_rate
#print axioms BitRace.PlusTrace.Cover.auto_complete
#print axioms BitRace.PlusTrace.Cover.selection
#print axioms BitRace.PlusTrace.Cover.baseline

def probe (n a : ℕ) :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let s := parts n
    let w := fast (EuclidStrip.binary (a:ZMod n) s.1) 1 none s.2
    (n,n.size,s.1,s.2.length,w.calls,w.order,run n a)
  else (0,0,0,0,0,0,false)

def cases9 : List ℕ := [34359738473,34359738451,34359738421,34359738599,
    39582418599937,79164837199873,83010348331692982273,332041393326771929089]
#eval cases9.map fun n => probe n 5
#eval [341,561,645,1105,1729,2047,91625968981].map fun n =>
  (n,quick n 1 [n-1] 2,run n 2)
#eval probe 18446744069414584321 5
def hints : List (ℕ × List ℕ) := [(34359738473,[7794859]),(34359738451,[346543,661]),
    (34359738421,[81808901]),(34359738599,[1010580547])]
def detail (v : ℕ × List ℕ) :=
  let n := v.1
  let l := v.2
  let r := (n-1)/l.prod
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let w := fast (EuclidStrip.binary (5:ZMod n) r) 1 none l
    (n,r,l.length,w.calls,w.order,valid n r l,decide (16*n.size*volume n r l ≤ n-1),verify n r l 5)
  else (0,0,0,0,0,false,false,false)
#eval hints.map detail

#guard hints.all fun v =>
  let s := suggest v.1
  s.2 == v.2 && s.1 > 1 && valid v.1 s.1 s.2 &&
    decide (16*v.1.size*volume v.1 s.1 s.2 ≤ v.1-1) && auto v.1 5
#guard cases9.all fun n => run n 5 && auto n 5
#guard (parts 79164837199873).1 == 18
#guard (parts 83010348331692982273).1 == 576

/-- 缺少素性核验会导致虚假的大阶。 -/
def forged (n : ℕ) :=
  quick n 1 [n-1] 2 && !(verify n 1 [n-1] 2) &&
    !(useHint n 1 [n-1] 2) && !(auto n 2)

#guard forged 341
#guard forged 91625968981
#guard (List.range 4096).all fun n => auto n 0 == decide n.Prime
#guard (List.range 256).all fun n =>
  (List.range 12).all fun a =>
    let s := parts n
    !(quick n s.1 s.2 a) || decide n.Prime

end BitRace.PlusTrace.Cover.Audit
