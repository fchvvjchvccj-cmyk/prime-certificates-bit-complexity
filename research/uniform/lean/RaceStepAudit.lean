import RaceStepRemain

/-! 回退实例与替代判据。比较普通指数链的长度，不把运算次数当作机器步数。 -/
namespace BitRace.PlusTrace.Step.Audit

def smallP := 182*1031^3+1
def bigP := 2026*1031^104+1
def alt : Solo.Job := ⟨1031,35,69,2026⟩

theorem oldBig : Solo.select bigP=none ∧ Fold.pick bigP=1052 := by
  have hb : bigP.size=1053 := by decide +kernel
  have hs : Solo.select bigP=none := fallback (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by omega)
  exact ⟨hs,by rw [full (by omega) hs,hb]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem direct : rescue bigP=some alt ∧ judge bigP 2=true ∧ width bigP=130 := by
  have he : rescue bigP=some alt := by decide +kernel
  refine ⟨he,?_,?_⟩
  · rw [judge,he];decide +kernel
  · rw [width,he];decide +kernel

theorem prime : bigP.Prime := safe direct.2.1

theorem constants :
    rounds 131072=131024 ∧ rounds 131072^2=17167288576 ∧
    (∀ m : ℕ, 131072 ≤ 6*m+12*(131072:ℕ).size+96 → 21794 ≤ m) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro m
  rw [show (131072:ℕ).size=18 by decide +kernel]
  omega

def info (n : ℕ) :=
  let w := Cover.parts n
  let c := (rescue n).getD ⟨0,0,0,0⟩
  (n.size,w.2.length,Solo.squares w.1 w.2.prod,
    Cover.check n w.1 w.2 2,c.q,c.j,c.s,c.E.size,width n,judge n 2,Solo.squares c.E c.Q)
#eval info smallP
#eval info bigP
#guard Cover.check bigP (Cover.parts bigP).1 (Cover.parts bigP).2 2
#guard (Cover.parts bigP).2.length == 42
#guard Solo.squares alt.E alt.Q == 1051
#guard Solo.squares (Cover.parts bigP).1 (Cover.parts bigP).2.prod == 1051
#guard (List.range 256).all fun j =>
  let n := j+1
  let v := peel 3 n.size.size n
  v.1*3^v.2 == n && v.1%3 != 0
#guard rescue bigP == some alt
#guard judge bigP 2 && width bigP == 130
#guard (List.range 4096).all fun n => judge n 1 == decide n.Prime

#print axioms BitRace.PlusTrace.Step.family
#print axioms BitRace.PlusTrace.Step.move
#print axioms BitRace.PlusTrace.Step.interval
#print axioms BitRace.PlusTrace.Step.capacity
#print axioms BitRace.PlusTrace.Step.limited
#print axioms BitRace.PlusTrace.Step.roots
#print axioms BitRace.PlusTrace.Step.payment
#print axioms BitRace.PlusTrace.Step.path_bound
#print axioms BitRace.PlusTrace.Step.density
#print axioms BitRace.PlusTrace.Step.most
#print axioms BitRace.PlusTrace.Step.exceeds
#print axioms BitRace.PlusTrace.Step.fail
#print axioms BitRace.PlusTrace.Step.barrier
#print axioms BitRace.PlusTrace.Step.growth
#print axioms BitRace.PlusTrace.Step.binary
#print axioms BitRace.PlusTrace.Step.first
#print axioms BitRace.PlusTrace.Step.second
#print axioms BitRace.PlusTrace.Step.partialCost
#print axioms BitRace.PlusTrace.Step.required
#print axioms BitRace.PlusTrace.Step.bypass
#print axioms BitRace.PlusTrace.Step.compiled
#print axioms BitRace.PlusTrace.Step.extracted
#print axioms BitRace.PlusTrace.Step.entire
#print axioms BitRace.PlusTrace.Step.rescued
#print axioms BitRace.PlusTrace.Step.safe
#print axioms BitRace.PlusTrace.Step.bounds
#print axioms BitRace.PlusTrace.Step.rate
#print axioms BitRace.PlusTrace.Step.witness
#print axioms BitRace.PlusTrace.Step.remains
#print axioms BitRace.PlusTrace.Step.still
#print axioms BitRace.PlusTrace.Step.Audit.oldBig
#print axioms BitRace.PlusTrace.Step.Audit.direct
#print axioms BitRace.PlusTrace.Step.Audit.prime
#print axioms BitRace.PlusTrace.Step.Audit.constants

end BitRace.PlusTrace.Step.Audit
