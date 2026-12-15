import Mathlib

namespace BitRace.Slant

open Finset

def moment (s : Finset ℕ) (f : ℕ → ℚ) (a : ℕ → ℕ) (h : ℕ) :=
  ∑ i ∈ s, f i * (Nat.choose (a i) h : ℚ)

theorem step (s : Finset ℕ) (f : ℕ → ℚ) (a : ℕ → ℕ) (h : ℕ) :
    (h+1:ℚ) * moment s f a (h+1) =
    moment s (fun i => (a i:ℚ) * f i) a h - h * moment s f a h := by
  unfold moment
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : h ≤ a i
  · have p := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (a i) h)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub e] at p
    push_cast at p
    linear_combination f i * p
  · have l : a i < h := by omega
    rw [Nat.choose_eq_zero_of_lt l, Nat.choose_eq_zero_of_lt (show a i < h+1 by omega)]
    simp

-- 线性换下标时，低阶矩的消失消去常数平移。
theorem changeIndex (s : Finset ℕ) (a : ℕ → ℕ) (d t : ℚ)
    (ha : ∀ i ∈ s, (a i:ℚ) = d*i+t) (h : ℕ) (f : ℕ → ℚ)
    (hz : ∀ l < h, moment s f id l = 0) :
    moment s f a h = d^h * moment s f id h := by
  induction h generalizing f with
  | zero => simp [moment]
  | succ h ih =>
    let g : ℕ → ℚ := fun i => (i:ℚ)*f i
    have e : moment s f id h = 0 := hz h (by omega)
    have e' : moment s f a h = 0 := by
      rw [ih f (fun l hl => hz l (by omega)), e, mul_zero]
    have he : ∀ l < h, moment s g id l = 0 := by
      intro l hl
      have r := step s f id l
      rw [hz (l+1) (by omega), hz l (by omega)] at r
      change (_:ℚ)*0 = moment s g id l - _ at r
      linarith
    have he' : moment s (fun i => (a i:ℚ)*f i) a h =
        d * moment s g a h + t * moment s f a h := by
      unfold moment
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      dsimp [g]
      rw [ha i hi]
      ring
    have r := step s f id h
    change _ = moment s g id h - _ at r
    rw [e, mul_zero, sub_zero] at r
    apply mul_left_cancel₀ (show (h:ℚ)+1 ≠ 0 by positivity)
    rw [step, he', ih g he, e', ← r, pow_succ]
    ring

theorem both (s : Finset ℕ) (I J h : ℕ) (f : ℕ → ℚ)
    (hs : ∀ i ∈ s, I ≤ i ∧ i ≤ J) (hz : ∀ l < h, moment s f id l = 0) :
    moment s f id h = moment s f (fun i => i-I) h ∧
    moment s f id h = (-1)^h * moment s f (fun i => J-i) h := by
  have a := changeIndex s (fun i => i-I) 1 (-I) (by
    intro i hi
    rw [Nat.cast_sub (hs i hi).1]
    ring) h f hz
  have b := changeIndex s (fun i => J-i) (-1) J (by
    intro i hi
    rw [Nat.cast_sub (hs i hi).2]
    ring) h f hz
  constructor
  · simpa using a.symm
  · rw [b, ← mul_assoc, ← mul_pow]
    norm_num

end BitRace.Slant
