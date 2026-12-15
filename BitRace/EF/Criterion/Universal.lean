import BitRace.EF.Criterion.Wide
import BitRace.EF.Criterion.Tolerance

/-!
统一抽样方案。无需知道 p−1 的大素因子分布。后端可以用其他证明替代坏字，
也可以直接拒绝。所有选择的实际核验仍须满足 E。
-/

namespace BitRace.EF.Criterion.LargeOrder

open Finset BitRace.Replay OddCredit

variable {S : Type} {b m p w : ℕ} {T : Tree}

def radius (b : ℕ) := (b+2)/3
def need (b : ℕ) := 2 * radius b + b.size + 3
def width (b : ℕ) := 3*b/4

private theorem exp_le (j : ℕ) (hj : 10 ≤ j) : 24 * (j + 1) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem widths (hb : 512 ≤ b) : 0 < need b ∧ need b ≤ width b ∧ width b + 2 ≤ b := by
  have h : b.size ≤ b/24 := Nat.size_le.mpr (lt_of_lt_of_le (by omega) (exp_le _ (by omega)))
  unfold need radius width
  omega

theorem uniform_miss (hp : p.Prime) (hl : need p.size ≤ w) (hu : w + 2 ≤ p.size) :
    (misses p w).card * (8 * p.size) ≤ 2 ^ w := by
  let t := 2 ^ radius p.size - 1
  have he : t+1 = 2 ^ radius p.size := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have h₁ : 2 ^ w < p := (Nat.pow_lt_pow_right (by decide) (by omega : w < w+1)).trans_le
    (Nat.lt_size.mp (by omega))
  have h₂ : p < (t+1)^3 := by
    rw [he, ← pow_mul]
    exact (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide) (by unfold radius; omega))
  have h₃ := miss_count hp h₁ h₂
  calc
    _ ≤ ((t+1)*(t+1)) * (8 * 2 ^ p.size.size) := Nat.mul_le_mul
      (h₃.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left (t+1) (Nat.le_succ t))))
      (Nat.mul_le_mul_left _ (Nat.lt_size_self _).le)
    _ = 2 ^ need p.size := by
      rw [he, need, two_mul, pow_add, pow_add, show 8 = (2:ℕ)^3 by decide]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hl

/-- 只规定成功字的行为。其余叶容许任意处理，按 E 给出的实际时钟付费。 -/
def Covers (T : Tree) (n w : ℕ) : Prop :=
  ∀ i : Word w, Pass n (i.val+1) → T.accept (tape w i) = true

theorem pays_of_count (hb : 256 ≤ p.size)
    (he' : (misses p w).card * (8*p.size) ≤ 2^w)
    (hu : w ≤ p.size) (ht : Fast T p.size) (hr : Covers T p w) :
    1 < Tree.credit (CM.U p.size) T := by
  classical
  apply subset_profit (G := (misses p w)ᶜ.image (tape w)) hb ht
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine ⟨hr i ?_, by rw [length]; omega⟩
    by_contra hm
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,hm⟩)
  · have hh : (misses p w).card ≤ 2 ^ w := by simpa using card_le_univ (misses p w)
    have he : ((misses p w).card : ℚ) / 2 ^ w ≤ 1 / (8 * (p.size : ℚ)) := by
      have : 0 < (p.size : ℚ) := by exact_mod_cast (show 0 < p.size by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast he'
    refine (sub_le_sub_left he 1).trans_eq ?_
    rw [sum_image (tape_inj w).injOn]
    simp only [weight, length, sum_const, card_compl, nsmul_eq_mul, Fintype.card_fin,
      Nat.cast_sub hh, Nat.cast_pow, Nat.cast_ofNat]
    field_simp

theorem pays (hp : p.Prime) (hb : 256 ≤ p.size) (hl : need p.size ≤ w)
    (hu : w + 2 ≤ p.size) (ht : Fast T p.size) (hr : Covers T p w) :
    1 < Tree.credit (CM.U p.size) T := by
  exact pays_of_count hb (uniform_miss hp hl hu) (by omega) ht hr

theorem profit (hp : p.Prime) (hb : 512 ≤ p.size) (ht : Fast T p.size)
    (hr : Covers T p (width p.size)) : 1 < Tree.credit (CM.U p.size) T :=
  pays hp (by omega) (widths hb).2.1 (widths hb).2.2 ht hr

/-- 同一套针对所有充分大奇数的后端规范。小数仍由原先的小规模判定处理。 -/
theorem universal_frozen [Fintype S] (P : OddPlan S) (hm : 512 ≤ m)
    (small : ∀ n : ℕ, n % 2 = 1 → n.size < m →
      (n.Prime → ∃ z, (P.tree n).accept z = true) ∧
      ∀ z, (P.tree n).accept z = true → n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size)
    (safe : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ z, (P.tree n).accept z = true →
      0 < z.length ∧ ∃ a, Pass n a)
    (cover : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → n.Prime → Covers (P.tree n) n (width n.size))
    (reject : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V n.size) :
    D3.Frozen := by
  refine P.frozen (by omega : 65 ≤ m) ?_ (fun n ho hl => (small n ho hl).1) reject ?_
  · intro n ho z ha
    rcases lt_or_ge n.size m with hl | hl
    · obtain ⟨hp,hz,hh⟩ := (small n ho hl).2 z ha
      exact ⟨hp,hz,fun _ => hh⟩
    obtain ⟨hz,a,h⟩ := safe n ho hl z ha
    exact ⟨sound h,hz,fun h' => (hl.not_gt h').elim⟩
  · intro p ho hl hp
    exact profit hp (hm.trans hl) ((reject_iff (by omega)).mp (reject p ho hl)) (cover p ho hl hp)

end BitRace.EF.Criterion.LargeOrder
