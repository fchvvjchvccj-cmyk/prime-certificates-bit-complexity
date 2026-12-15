import BitRace.EF.Criterion.Catalog
import BitRace.Speed

/-!
只在确实有互不重叠的指令位置时收取读写费。把可压缩的控制信息、
分数表示和能够省掉的搬运分开，避免把程序实现的限制误加到素性判据本身。
-/

namespace BitRace.EF.Criterion

open Finset

variable {m p a t saved : ℕ} {B : Book m} {A : Finset ℕ}

/-- 给定字段的长度。若少于门槛，则表中有一个解码解释。 -/
def Priced (B : Book m) (p a : ℕ) (len : Side → ℕ → ℕ) (s : Side) (i : ℕ) : Prop :=
  len s i < width m s i →
    ∃ r ∈ B.short s a i (key s (128 * m) p i), Represents p a (exponent s (128 * m) p i) r

/-- 不补前导零的标准余数是一个特例。 -/
def binaryBook (m : ℕ) (hm : 0 < m) : Book m where
  short s _ i _ := (range (2 ^ width m s i)).image fun v => (v, 1)
  few s _ i _ := by
    refine card_image_le.trans ?_
    rw [card_range]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  small s _ i _ r hr := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
    change v < 2 ^ (2 * (128 * m)) ∧ 0 < 1 ∧ 1 < 2 ^ (2 * (128 * m))
    have hw : width m s i ≤ 2 * (128 * m) := by unfold width; omega
    exact ⟨(mem_range.mp hv).trans_le (Nat.pow_le_pow_right (by decide) hw), by decide,
      Nat.one_lt_two_pow (by omega)⟩

def binaryLength (b p a : ℕ) (s : Side) (i : ℕ) : ℕ :=
  (a ^ exponent s b p i % p).size

theorem binary_priced (hm : 0 < m) (p a : ℕ) (s : Side) (i : ℕ) :
    Priced (binaryBook m hm) p a (binaryLength (128 * m) p a) s i := by
  intro hl
  let x := a ^ exponent s (128 * m) p i
  have hx : x % p < 2 ^ width m s i := Nat.size_le.mp hl.le
  refine ⟨(x % p, 1), mem_image.mpr ⟨_, mem_range.mpr hx, rfl⟩, ?_⟩
  simpa [Represents, x] using ((Nat.mod_modEq x p).symm.pow 2)

/-- 左向算法的一行含前后各一个不同的前缀，右向算法只计一个当前幂。 -/
def row (left : Bool) (len : Side → ℕ → ℕ) (i : ℕ) : ℕ :=
  if left then len .high i + len .low i else len .square i

def rowBound (m : ℕ) (left : Bool) (j : ℕ) : ℕ :=
  row left (width m) (2 * m + j)

/-- 形式上只使用真实时间区间里的不交位置。saved 是未实际写回或读出的位数上界。
    不给位置附加指令类型，这会放宽对实现的要求。 -/
def Accounts (m : ℕ) (left : Bool) (len : Side → ℕ → ℕ) (t saved : ℕ) : Prop :=
  ∃ (slots : ℕ → Finset (Fin t)) (skip : ℕ → ℕ),
    (↑(range (60 * m)) : Set ℕ).PairwiseDisjoint slots ∧
    (∑ j ∈ range (60 * m), skip j) ≤ saved ∧
    ∀ j ∈ range (60 * m), 2 * row left len (2 * m + j) ≤ (slots j).card + skip j

def Stored (B : Book m) (A : Finset ℕ) (p t saved : ℕ) : Prop :=
  ∃ a ∈ A, 2 ≤ a ∧ a < p ∧ ∃ (left : Bool) (len : Side → ℕ → ℕ),
    (∀ i, 2 * m ≤ i → i < 62 * m →
      if left then Priced B p a len .high i ∧ Priced B p a len .low i
      else Priced B p a len .square i) ∧ Accounts m left len t saved

/-- 反向求和免去了在自然数上处理一半与截断减法。 -/
theorem exact_rows (m : ℕ) (left : Bool) :
    2 * (∑ j ∈ range (60 * m), rowBound m left j) =
      if left then 14400 * m ^ 2 + 240 * m else 11040 * m ^ 2 + 60 * m := by
  let L := 60 * m
  let C := if left then 240 * m + 4 else 184 * m + 1
  have h (j : ℕ) (hj : j ∈ range L) :
      rowBound m left j + rowBound m left (L - 1 - j) = C := by
    have := mem_range.mp hj
    unfold L at *
    cases left <;> simp [rowBound, row, width, extra, C] <;> omega
  have hsum := sum_const_nat (s := range L) h
  rw [sum_add_distrib, sum_range_reflect, card_range, ← two_mul] at hsum
  rw [hsum]
  cases left <;> simp [C, L] <;> ring

theorem stored_lower (hard : Hard m p B A) (hs : Stored B A p t saved) :
    11040 * m ^ 2 + 60 * m ≤ t + saved := by
  obtain ⟨a, ha, ha₂, hap, left, len, hfields, slots, skip, hdisj, hskip, hcost⟩ := hs
  have hl (s : Side) (i : ℕ) (hi : 2 * m ≤ i) (hi' : i < 62 * m)
      (hf : Priced B p a len s i) : width m s i ≤ len s i := by
    by_contra! h
    obtain ⟨r, hr, he⟩ := hf h
    exact hard a ha ha₂ hap i hi hi' s r hr he
  have h₁ : 2 * (∑ j ∈ range (60 * m), rowBound m left j) ≤
      ∑ j ∈ range (60 * m), ((slots j).card + skip j) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    refine le_trans (Nat.mul_le_mul_left _ ?_) (hcost j hj)
    have hi : 2 * m ≤ 2 * m + j := by omega
    have hi' : 2 * m + j < 62 * m := by have := mem_range.mp hj; omega
    have hf := hfields _ hi hi'
    cases left
    · exact hl .square _ hi hi' hf
    · exact Nat.add_le_add (hl .high _ hi hi' hf.1) (hl .low _ hi hi' hf.2)
  rw [exact_rows, sum_add_distrib, ← card_biUnion hdisj] at h₁
  have ht := card_le_univ ((range (60 * m)).biUnion slots)
  rw [Fintype.card_fin] at ht
  split at h₁ <;> omega

/-- 即使忽略所有其他开销，低于 U 也至少需要这一级别的融合节省。 -/
theorem saving_needed (hard : Hard m p B A) (hs : Stored B A p t saved)
    (ht : t < CM.U (128 * m)) :
    352 * m ^ 2 < 3 * saved + 2892 * m := by
  nlinarith only [stored_lower hard hs, ht, CM.U_upper (128 * m)]

theorem no_storage (hm : 64 ≤ m) (hard : Hard m p B A) (ht : t < CM.U (128 * m)) :
    ¬ Stored B A p t 0 := by
  intro hs
  nlinarith [saving_needed hard hs ht]

/-- 失败照付的 F 必定给出至少一片花费低于 U 的真正成功叶。 -/
theorem cheap_success {P : Candidate} {b : ℕ} (hf : GenerateAt P.M b) (hp : p.Prime)
    (hs : p.size = b) : ∃ z ∈ P.M.ok p, P.M.g p z < CM.U b := by
  by_contra! h
  have ht := (Integration.generatorBound_iff P.M b).mp ((generateAt_iff P b).mp hf)
    p hp hs
  unfold Machines.G at ht
  apply (not_le.mpr ((div_lt_iff₀ (success_pos P hp)).mp ht))
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ z ∈ P.M.ok p, weight z * (P.M.g p z : ℚ)) ?_ ?_
  · refine Finset.sum_le_sum fun z hz => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h z hz)) (weight_pos z).le
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun z _ _ => mul_nonneg (weight_pos z).le (Nat.cast_nonneg _)

/-- 对同一个困难输入与成功叶，生成和核验都必须绕过这里刻画的读写模式。
    判据可以随输入、选择位切换底数和方向。 -/
theorem must_escape {P : Candidate} (hm : 64 ≤ m) (he : VerifyAt P.M (128 * m))
    (hf : GenerateAt P.M (128 * m)) (B : Book m) (hA : A.card ≤ 2 ^ m)
    (ha : ∀ a ∈ A, a < 2 ^ (128 * m)) :
    ∃ p ∈ primesAt (128 * m), ∃ z ∈ P.M.ok p,
      ¬ Stored B A p (P.M.g p z) 0 ∧ ¬ Stored B A p (P.M.v p (P.M.out p z).2) 0 := by
  obtain ⟨p, hp, ho⟩ := outside hm B hA ha
  have hard := outside_hard hm hp ho
  obtain ⟨hp', hs⟩ := mem_primesAt.mp hp
  obtain ⟨z, hz, ht⟩ := cheap_success (P := P) hf hp' hs
  have hv := (verifyAt_iff_all P (by omega : 65 ≤ 128 * m)).mp he p (P.M.out p z).2 hs
  exact ⟨p, hp, z, hz, no_storage hm hard ht, no_storage hm hard (hv.trans_le (CM.V_le_U _))⟩

end BitRace.EF.Criterion
