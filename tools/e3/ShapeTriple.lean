import tools.e3.ShapeFrozen

/-! 三项强伪素数族。先取 h=171，每次把 h 乘三。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def gap (k : ℕ) := 19*3^(k+2)
def triple (k : ℕ) := rep (gap k) 3

theorem room (k : ℕ) : 3^k < gap k ∧ 171 ≤ gap k := by
  have : 0 < (3:ℕ)^k := by positivity
  rw [gap,pow_add]
  omega

theorem expands (h : ℕ) : rep h 3 = 2^h*(2^h+1)+1 := by
  simp [rep,Finset.sum_range_succ]
  ring

theorem triple_odd (k : ℕ) : Odd (triple k) := by
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (show gap k ≠ 0 by have := room k;omega)
  rw [triple,expands,e,pow_succ',mul_assoc]
  exact ⟨_,rfl⟩

theorem triple_size (k : ℕ) : (triple k).size = 2*gap k + 1 := by
  have hi := (room k).2
  have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : gap k ≠ 0)
  rw [triple,expands]
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    rw [pow_succ,pow_mul']
    nlinarith
  · apply Nat.lt_size.mpr
    rw [pow_mul']
    nlinarith

theorem triple_comp (k : ℕ) : ¬(triple k).Prime := by
  intro hp
  have := restriction (show 0 < gap k by have := room k;omega) (by decide : 1 < 3)
    hp (by decide : Nat.Prime 19) (dvd_mul_of_dvd_left (dvd_mul_right 19 _) _)
  contradiction

theorem lift_three (dv : 3 ∣ x+1) :
    3*(x+1) ∣ x^3+1 := by
  have a : 3*(x+1) ∣ (x+1)^2*(x+1) := Nat.mul_dvd_mul (dv.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) dvd_rfl
  have e : (x+1)^2*(x+1) = x^3+1+3*(x+1)*x := by ring
  rw [e] at a
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp a

theorem period (k : ℕ) : gap k * 3 ∣ 2^(gap k)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step : gap (k+1) = gap k*3 := by unfold gap;rw [pow_succ 3 (k+2)];ring
    rw [step,pow_mul,mul_comm (gap k*3)]
    exact (Nat.mul_dvd_mul_left 3 ih).trans
      (lift_three ((dvd_mul_left _ _).trans ih))

theorem passes (k : ℕ) : 2^(2^(gap k)+1) ≡ 1 [MOD triple k] := by
  obtain ⟨u,e⟩ := period k
  rw [e,pow_mul,← one (by have := room k;omega : 0 < gap k) 3]
  have base : (2^(gap k)-1)*rep (gap k) 3+1 ≡ 1 [MOD triple k] := by
    unfold triple
    simp [Nat.ModEq,Nat.add_mod]
  simpa using base.pow u

end BitRace.Replay.Composite.ShapeTest
