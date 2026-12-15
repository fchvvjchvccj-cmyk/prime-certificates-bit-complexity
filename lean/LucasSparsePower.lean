import LucasSparseEnd

namespace LucasSparsePower
open LucasSparseWalk LucasSparseEnd
variable {j l h k : ℕ}

theorem three : Bound 6 3 3 := by
  refine ⟨by decide,?_,?_,by decide⟩
  · intro i hi;interval_cases i <;> decide
  intro i hi hi';interval_cases i <;> decide

theorem four (hl : 3≤l) (hj : j≤3*l) : Bound j l 4 := by
  have v : (343:ℤ)≤7^l := pow_le_pow_right₀ (by decide : (1:ℤ)≤7) hl
  refine ⟨by omega,?_,?_,?_⟩
  · intro i hi
    apply le_trans _ v
    interval_cases i <;> decide
  · intro i hi hi' bad
    have u := (pow_dvd_pow (7:ℤ) hl).trans bad
    interval_cases i <;> revert u <;> decide
  · have u := pow_le_pow_right₀ (by decide : (1:ℤ)≤7) hj
    rw [mul_comm 3,pow_mul] at u
    have s : scale 4=64 := by decide
    rw [s]
    nlinarith only [u,mul_pos (show 0<(7:ℤ)^l-128 by omega)
      (show 0<((7:ℤ)^l)^3 by positivity)]

theorem twoSevenths (hk : 21≤k) : Bound (3*k/7) (k-2*(3*k/7)) 4 :=
  four (by omega) (by omega)

theorem coeff (i : ℕ) : 0 < term (-197) 0 1 (i+1) ∧
    term (-197) 0 1 i ≤ term (-197) 0 1 (i+1) ∧
    term (-197) 0 1 (i+1) ≤ (200:ℤ)^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [term,pow_succ]
    have z : 0≤term (-197) 0 1 i := by
      cases i with
      | zero => decide
      | succ i =>
        have pos (j : ℕ) : 0≤term (-197) 0 1 j := by
          induction j using Nat.twoStepInduction with
          | zero => decide
          | one => decide
          | more j a b => rw [term];linarith
        apply pos
    omega

theorem sc (i : ℕ) : scale i ≤ (2:ℤ)^(i*i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [scale]
    have e := mul_le_mul_of_nonneg_left ih (show (0:ℤ)≤2^i by positivity)
    rw [←pow_add] at e
    exact e.trans (pow_le_pow_right₀ (by decide) (by nlinarith))

theorem many (hh : 1≤h) (hl : 6*h≤l) (hj : j+h*h+1≤l*h) : Bound j l h := by
  have u : (7:ℤ)^(6*h)≤7^l := pow_le_pow_right₀ (by decide) hl
  have v : (343:ℤ)≤7^l := pow_le_pow_right₀ (by decide : (1:ℤ)≤7) (by omega : 3≤l)
  refine ⟨by omega,?_,?_,?_⟩
  · intro i hi
    have e := pow_le_pow_left₀ (by decide : (0:ℤ)≤6) (by decide : (6:ℤ)≤7) i
    have a := pow_le_pow_right₀ (by decide : (1:ℤ)≤7) (by omega : i+1≤l)
    rw [pow_succ] at a;linarith
  · intro i hi hi' dv
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨p,_,r⟩ := coeff i
      have z := Int.le_of_dvd (show 0<term (-197) 0 1 (i+1)^2 by positivity) dv
      have b := pow_le_pow_left₀ p.le r 2
      rw [←pow_mul,mul_comm,pow_mul] at b
      have w := pow_le_pow_left₀ (by decide : (0:ℤ)≤200^2)
        (by decide : (200:ℤ)^2 ≤ 7^6) i
      rw [←pow_mul 7] at w
      have ct := pow_lt_pow_right₀ (by decide : (1:ℤ)<7) (by omega : 6*i<l)
      exact (not_le_of_gt ct) (z.trans (b.trans w))
  · have a := (sc h).trans (pow_le_pow_left₀ (by decide) (by decide : (2:ℤ)≤7) (h*h))
    have e := pow_le_pow_right₀ (by decide : (1:ℤ)≤7) hj
    rw [pow_succ,pow_add] at e
    rw [←pow_mul]
    exact lt_of_lt_of_le (by
      have z := mul_le_mul_of_nonneg_right a (show (0:ℤ)≤7^j by positivity)
      nlinarith only [z,mul_pos (show (0:ℤ)<7^(h*h) by positivity) (show (0:ℤ)<7^j by positivity)]) e
end LucasSparsePower
