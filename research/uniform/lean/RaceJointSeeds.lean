import RaceJointRun

/-! 从两个独立种子构造见证。给定因子分解、余数与树，核验不再使用种子。 -/
namespace BitRace.OrbitEnd.Joint
open PlusTrace

def power {n : ℕ} (x : ZMod n) (j : ℕ) : ZMod n :=
  if j=0 then 1 else
    let y := power x (j/2)
    if j%2=0 then y^2 else y^2*x
termination_by j
decreasing_by omega

theorem powerEq {n : ℕ} (x : ZMod n) (j : ℕ) : power x j=x^j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [power]
    split
    next h => simp [h]
    next h =>
      rw [ih (j/2) (by omega)]
      dsimp only
      split
      · rw [←pow_mul,show j/2*2=j by omega]
      · rw [←pow_mul,←pow_succ,show j/2*2+1=j by omega]

def genX (n F g : ℕ) := (power (g:ZMod n) ((n-1)/F)).val
def genA (n H s : ℕ) := (pair (s:ZMod n) ((n+1)/H)).1.val

def issue (w : Cert) (n g s : ℕ) : Cert :=
  { w with x:=genX n w.F g, a:=genA n w.H s }

def blank : Cert := { large with x:=0, a:=0 }

set_option maxRecDepth 16000 in
theorem generated : issue blank exampleN 11 5=large := by
  have x : genX exampleN 24461180928 11=87972146940575849463310 := by decide +kernel
  have a : genA exampleN 259 5=106219499826540945323278 := by decide +kernel
  unfold issue
  change {blank with x:=genX exampleN 24461180928 11,a:=genA exampleN 259 5}=large
  rw [x,a]
  rfl

theorem generatedPass : (issue blank exampleN 11 5).run exampleN=true := by
  rw [generated];exact largeAccepted

end BitRace.OrbitEnd.Joint
