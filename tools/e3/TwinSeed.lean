import tools.e3.TwinStep
namespace BitRace.Replay.Composite.TwinTape
open Columns Clock
noncomputable section
set_option exponentiation.threshold 16384
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2000000

open ForceLoop (cols)
def every : Seeded.Select := fun _ => true
def plan (split : Bool) (e : Book) := Seeded.plan (withGcd split e) (enc e) every
def trips (b : ℕ) := 11*cols b+6
def spent (b : ℕ) := trips b * trip b
def pay (b : ℕ) := extra b+2*b+spent b

theorem full (i b : ℕ) : Seeded.count every i b=b := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    rw [Seeded.count]
    simp only [every,ite_true]
    split <;> rw [ih] <;> omega

theorem allowance {b : ℕ} (hb : 2097152 ≤ b) :
    trips b ≤ 18*cols b ∧ 40*pay b ≤ b^2 ∧
    24*(3*(extra b+2*b)+5*spent b) ≤ 3*b^2 := by
  have h : 128*16384*cols b ≤ 129*b+128 := by unfold ForceLoop.cols;omega
  have g := Nat.mul_le_mul hb (le_refl b)
  have l := Nat.mul_le_mul h h
  refine ⟨by unfold trips ForceLoop.cols;omega,?_,?_⟩
  · unfold pay extra setup spent trips trip sweepTime wide
    linarith only [hb,h,g,l,Nat.zero_le (cols b)]
  · unfold extra setup spent trips trip sweepTime wide
    linarith only [hb,h,g,l,Nat.zero_le (cols b)]

/-- 对实际表使用原 Seeded，任意串验证最坏时间不需要算术假设。 -/
theorem timed (split : Bool) (e : Book) :
    ∃ k, ∃ a : Addr (Seeded.PC State) ≃ Fin (k+1), a (active (plan split e).start)=0 ∧
      (∀ n c u, BitRace.run k ((plan split e).machine a).ver false n c u =
        if ((plan split e).tree n).time c+1 ≤ u then some (((plan split e).tree n).accept c,[]) else none) ∧
      (∀ n z, z ∈ ((plan split e).tree n).leaves → ∀ u,
        BitRace.run k ((plan split e).machine a).gen true n z u =
        if ((plan split e).tree n).cost z ≤ u then some (((plan split e).tree n).accept z,z) else none) ∧
      ∀ n : ℕ, 2097152 ≤ n.size → ∀ c, ((plan split e).machine a).v n c < CM.V n.size :=
  Seeded.timed (withGcd split e) (enc e) every

theorem remaining {b : ℕ} (hb : 2097152 ≤ b) {q x : ℚ}
    (hq : 1/4 ≤ q) (hx : x < 3/40*(b:ℚ)^2) :
    (extra b:ℚ)+2*Seeded.count every 1 b + 5/3*(spent b+x) < base b*q := by
  have a : (24:ℚ)*(3*(extra b+2*(b:ℚ))+5*spent b) ≤ 3*(b:ℚ)^2 :=
    by exact_mod_cast (allowance hb).2.2
  rw [full,base]
  linarith only [a,hx,mul_le_mul_of_nonneg_left hq (sq_nonneg (b:ℚ))]

theorem enhanced {b : ℕ} (hb : 2097152 ≤ b) :
    15*cols b+8 ≤ 18*cols b ∧
    28*(extra b+2*b+(15*cols b+8)*trip b) ≤ b^2 := by
  have h : 128*16384*cols b ≤ 129*b+128 := by unfold ForceLoop.cols;omega
  have g := Nat.mul_le_mul hb (le_refl b)
  have l := Nat.mul_le_mul h h
  refine ⟨by unfold ForceLoop.cols;omega,?_⟩
  unfold extra setup trip sweepTime wide
  linarith only [hb,h,g,l,Nat.zero_le (cols b)]

theorem sample_time : cols 2097155=129 ∧ trips 2097155=1425 ∧
    extra 2097155+2*2097155+906*trip 2097155=68961809990 ∧
    setup 2097155+2097155+14+906*(trip 2097155-1)=68959711918 := by decide +kernel

end
end BitRace.Replay.Composite.TwinTape
