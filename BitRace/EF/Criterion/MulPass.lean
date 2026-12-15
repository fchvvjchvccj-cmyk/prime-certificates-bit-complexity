import BitRace.EF.Criterion.MulDigit

/-! 证明一次“乘一位并加到部分积”往返。标志位随 y 左移且不需要独立计数器。 -/

namespace BitRace.EF.Criterion.MulDigit

open Sweep

variable {K x y z t m a : ℕ} {q : Control K}

private theorem bottom (B : ℕ) (hB : 0 < B) (c t y a : ℕ) :
    let h := c + t % B + a * (y % B)
    (c + t + a * y) % B = h % B ∧
    (c + t + a * y) / B = h / B + t / B + a * (y / B) := by
  have he : c + t + a * y = c + t % B + a * (y % B) + B * (t / B + a * (y / B)) := by
    linarith only [Nat.mod_add_div t B, congrArg (a * ·) (Nat.mod_add_div y B)]
  dsimp only
  rw [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, add_assoc]
  exact ⟨rfl, by ac_rfl⟩

private theorem digit_push (d : Digit K) (y : ℕ) :
    digit K (d.val + 2 ^ K * y) = d ∧ (d.val + 2 ^ K * y) / 2 ^ K = y := by
  constructor
  · exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt d.isLt))
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt d.isLt, zero_add]

private theorem mark_push (v : Bool) (m : ℕ) :
    decide ((v.toNat + 2 * m) % 2 = 1) = v ∧ (v.toNat + 2 * m) / 2 = m := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Bool.toNat_lt _),
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Bool.toNat_lt _), zero_add]
  simp

private theorem mark_step (m : ℕ) : (decide (m % 2 = 1)).toNat + 2 * (m / 2) = m := by
  by_cases he : m % 2 = 1 <;> simp [he] <;> omega

theorem tick_spec (hr : Ready x y m q.factor.val a K) (t z : ℕ) :
    let v := tick q (lane K x y z t m)
    let T := q.carry.val + t + a * y
    v.2 = lane K x (q.prev.val + 2 ^ K * y) z T (q.mark.toNat + 2 * m) ∧
    Ready (x / 2 ^ K) (y / 2 ^ K) (m / 2) v.1.factor.val a K ∧
    v.1.carry.val + t / 2 ^ K + a * (y / 2 ^ K) = T / 2 ^ K ∧
    v.1.prev.val + 2 ^ K * (y / 2 ^ K) = y ∧
    v.1.mark.toNat + 2 * (m / 2) = m ∧
    (v.1.agree = true ↔ q.agree = true ∧ T % 2 ^ K = z % 2 ^ K) := by
  let b : Digit K := if decide (m % 2 = 1) then digit K x else q.factor
  have hb : b.val = if m % 2 = 1 then x % 2 ^ K else q.factor.val := by
    by_cases hm : m % 2 = 1 <;> simp [b, hm, digit]
  have he := advance hr
  dsimp only at he
  rw [← hb] at he
  let h := q.carry.val + t % 2 ^ K + b.val * (y % 2 ^ K)
  have h₀ : h / 2 ^ K < 2 ^ K := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (carry_fits q.carry b t y)
  have hh := bottom (2 ^ K) (by positivity) q.carry.val t y a
  dsimp only at hh
  rw [← he.1] at hh
  have h₁ : digit K (q.carry.val + t + a * y) = digit K h := Fin.ext hh.1
  dsimp only
  refine ⟨?_, he.2, ?_, Nat.mod_add_div _ _, mark_step m, ?_⟩
  · rw [lane, lane, (digit_push q.prev y).1, (mark_push q.mark m).1, h₁]
    rfl
  · change h / 2 ^ K % 2 ^ K + _ + _ = _
    rw [Nat.mod_eq_of_lt h₀]
    exact hh.2.symm
  · change (q.agree && decide (digit K h = digit K z)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, hh.1]
    rfl

/-- 低 n 列上的精确结果、末标志和匹配标志。所有高于 n 列的数值均按截断解释。 -/
theorem pass (e : Lane K ≃ Column (width K)) (n : ℕ) (hr : Ready x y m q.factor.val a K)
    (t z : ℕ) :
    let v := walk (rule e) q (rows e n x y z t m)
    let T := q.carry.val + t + a * y
    let M := q.mark.toNat + 2 * m
    v.2 = rows e n x (q.prev.val + 2 ^ K * y) z T M ∧
    (v.1.mark = true ↔ M / 2 ^ n % 2 = 1) ∧
    (v.1.agree = true ↔ q.agree = true ∧ T % (2 ^ K) ^ n = z % (2 ^ K) ^ n) := by
  induction n generalizing x y m q t z with
  | zero =>
    simp only [rows, walk, pow_zero, Nat.div_one, Nat.mod_one, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Bool.toNat_lt _), Bool.toNat_eq_one, and_true]
  | succ n ih =>
    let c := tick q (lane K x y z t m)
    have h₀ : rule e q (e (lane K x y z t m)) = (c.1, e c.2) := by
      simp [rule, c]
    obtain ⟨hc, hn, hq, hy, hm, hyes⟩ := tick_spec hr t z
    obtain ⟨ha, hb, hz⟩ := ih (q := c.1) hn (t / 2 ^ K) (z / 2 ^ K)
    rw [show c.1.prev.val + 2 ^ K * (y / 2 ^ K) = _ from hy,
        show c.1.carry.val + t / 2 ^ K + a * (y / 2 ^ K) = _ from hq,
        show c.1.mark.toNat + 2 * (m / 2) = _ from hm] at ha
    rw [show c.1.mark.toNat + 2 * (m / 2) = _ from hm] at hb
    rw [show c.1.carry.val + t / 2 ^ K + a * (y / 2 ^ K) = _ from hq,
      show c.1.agree = true ↔ _ from hyes, and_assoc, digit_and_tail] at hz
    simp only [rows, walk, h₀]
    refine ⟨?_, ?_, hz⟩
    · rw [ha, (digit_push q.prev y).2, (mark_push q.mark m).2, show c.2 = _ from hc]
    · rw [pow_succ' 2, ← Nat.div_div_eq_div_mul, (mark_push q.mark m).2]
      exact hb

end BitRace.EF.Criterion.MulDigit
