import RaceSoloBill

/-! 第十轮的一般定理、公理和边界样例。 -/
namespace BitRace.PlusTrace.Solo.Audit

#print axioms BitRace.PlusTrace.Solo.witness
#print axioms BitRace.PlusTrace.Solo.force
#print axioms BitRace.PlusTrace.Solo.Valid.oneFactor
#print axioms BitRace.PlusTrace.Solo.sound
#print axioms BitRace.PlusTrace.Solo.prime_iff
#print axioms BitRace.PlusTrace.Solo.exactRoots
#print axioms BitRace.PlusTrace.Solo.exactBad
#print axioms BitRace.PlusTrace.Solo.pairs
#print axioms BitRace.PlusTrace.Solo.dense
#print axioms BitRace.PlusTrace.Solo.single
#print axioms BitRace.PlusTrace.Solo.short
#print axioms BitRace.PlusTrace.Solo.selected
#print axioms BitRace.PlusTrace.Solo.back
#print axioms BitRace.PlusTrace.Solo.rate
#print axioms BitRace.PlusTrace.Solo.harmonic
#print axioms BitRace.PlusTrace.Solo.expensive
#print axioms BitRace.PlusTrace.Solo.double
#print axioms BitRace.PlusTrace.Solo.tree
#print axioms BitRace.PlusTrace.Solo.packed
#print axioms BitRace.PlusTrace.Solo.candidate
#print axioms BitRace.PlusTrace.Solo.polylog
#print axioms BitRace.PlusTrace.Solo.best_rate
#print axioms BitRace.PlusTrace.Solo.length_bound
#print axioms BitRace.PlusTrace.Solo.miss_bound
#print axioms BitRace.PlusTrace.Solo.existsWord
#print axioms BitRace.PlusTrace.Solo.safe
#print axioms BitRace.PlusTrace.Solo.Uniform.accepts
#print axioms BitRace.PlusTrace.Solo.Uniform.losses
#print axioms BitRace.PlusTrace.Solo.Uniform.profit
#print axioms BitRace.PlusTrace.Solo.frozen
#print axioms BitRace.PlusTrace.Solo.Box.dense
#print axioms BitRace.PlusTrace.Solo.Box.recover
#print axioms BitRace.PlusTrace.Solo.split_exists
#print axioms BitRace.PlusTrace.Solo.sequential
#print axioms BitRace.PlusTrace.Solo.primes

def huge : ℕ := 3091*2^4096+1
def nums : List ℕ := [34359738473,34359738451,34359738421,34359738599,39582418599937,
  79164837199873,83010348331692982273,332041393326771929089,91625968981,huge]
def summary10 (n : ℕ) :=
  let c := (Solo.select n).getD ⟨0,0,0,0⟩
  (n.size,c.q,c.j,c.s,c.r,c.E.size,Solo.wide n c,Solo.width n c,Solo.level n.size c.E.size,
    Solo.length n, Solo.accept n (if n=huge then 3 else 5))
#eval nums.map summary10

#guard Solo.select 34359738451 == some ⟨346543,0,1,99150⟩
#guard Solo.length 34359738451 == 25
#guard Solo.accept 34359738451 5
#guard Solo.length huge == 256
#guard Solo.accept huge 3
#guard !(Solo.accept 91625968981 5)
#guard Solo.select 91625968981 == none

-- 幂条件可以在只有一个素因子给出所需阶时成立，因此不能跳过余类筛。
#guard EuclidStrip.binary (19:ZMod 153) 76 == 118
#guard (118:ZMod 153)^2 == 1 && Nat.gcd 117 153 == 9
#guard Cover.rows 8 153 && !(test 153 ⟨2,2,1,19⟩ 19)
#guard EuclidStrip.binary (3:ZMod 121) 24 != 1 && EuclidStrip.binary (3:ZMod 121) 120 == 1
#guard Cover.rows 5 121 && !(test 121 ⟨5,0,1,24⟩ 3)

-- 若删掉互素前提，模九的非平凡三次单位根在模三时退化。
#guard (4:ZMod 9)^3 == 1 && (4:ZMod 9) != 1 && (4:ZMod 3) == 1
#guard (List.range 4096).all fun n => Solo.accept n 1 == decide n.Prime
#guard (List.range 256).all fun n =>
  (List.range 16).all fun a => !(test n (dyadic n) a) || !(eligible n (dyadic n)) || decide n.Prime

end BitRace.PlusTrace.Solo.Audit
