import Mathlib

/-!
量化固定个数大素数幂的覆盖缺口。样本数量是显式输入，未把外部解析数论论文
写成 Lean 公理。第一条只用素数幂的首次越界、整除和有限集合计数。
-/

namespace BitRace.EF.Criterion.Coverage

open Finset

variable {L T Y J p F : ℕ} {A : Finset ℕ}

def Smooth (p L : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ L

def SmallPowers (p T : ℕ) : Prop :=
  ∀ q r : ℕ, q.Prime → q ^ r ∣ p - 1 → q ^ r ≤ T

/-- 若所有样本都含某个过大的素数幂，样本至多 L ⌊Y/T⌋ 个。 -/
theorem rare (ht : 0 < T) (h : ∀ p ∈ A, 1 < p ∧ p ≤ Y ∧ Smooth p L ∧ ¬ SmallPowers p T) :
    A.card ≤ L * (Y / T) := by
  let f (i : ℕ × ℕ) := (i.2 + 1) * (i.1 + 1) ^ (Nat.log (i.1 + 1) T + 1) + 1
  have hs : A ⊆ ((range L ×ˢ range (Y / T)).image f) := by
    intro p hp
    obtain ⟨hp₀,hp₁,hs,hr⟩ := h p hp
    unfold SmallPowers at hr
    push Not at hr
    obtain ⟨q,r,hq,hd,hr⟩ := hr
    have h₀ := hq.one_lt
    have hr₀ : 0 < r := by
      by_contra! h₁
      rw [show r = 0 by omega, pow_zero] at hr
      omega
    have hq₀ := hs q hq (dvd_trans (dvd_pow_self q hr₀.ne') hd)
    let Q := q ^ (Nat.log q T + 1)
    have hd' : Q ∣ p - 1 := (pow_dvd_pow q (Nat.log_lt_of_lt_pow ht.ne' hr)).trans hd
    have he := Nat.div_mul_cancel hd'
    have hQ : T < Q := Nat.lt_pow_succ_log_self h₀ _
    let d := (p - 1) / Q
    have hd₀ : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hd') (by omega)
    have hd₁ : d ≤ Y / T := by
      rw [Nat.le_div_iff_mul_le ht]
      exact (Nat.mul_le_mul_left d hQ.le).trans (he.le.trans (by omega))
    refine mem_image.mpr ⟨(q-1,d-1), mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    simp only [f, Nat.sub_add_cancel h₀.le, Nat.sub_add_cancel hd₀]
    exact congrArg (· + 1) he |>.trans (Nat.sub_add_cancel hp₀.le)
  simpa only [card_product, card_range] using (card_le_card hs).trans card_image_le

theorem avoid (ht : 0 < T) (h : ∀ p ∈ A, 1 < p ∧ p ≤ Y ∧ Smooth p L)
    (ha : L * Y < T * A.card) : ∃ p ∈ A, SmallPowers p T := by
  by_contra! hc
  have he := rare (A := A) ht (fun p hp =>
    ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2,hc p hp⟩)
  apply ha.not_ge
  apply (Nat.mul_le_mul_left T he).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left L (Nat.mul_div_le _ _)

/-- 一旦所有素数幂都小，任何较大的阶至少要用 J+1 个不同的素因子。 -/
theorem many (ht : 0 < T) (hp : SmallPowers p T) (hf : F ∣ p - 1) (hs : T ^ J < F) :
    J < F.primeFactors.card := by
  have hF : F ≠ 0 := (Nat.zero_le _).trans_lt hs |>.ne'
  by_contra! hc
  apply hs.not_ge
  calc
    F = ∏ q ∈ F.primeFactors, q ^ F.factorization q :=
      Nat.prod_primeFactors_pow_factorization hF
    _ ≤ T ^ F.primeFactors.card := prod_le_pow_card _ _ _ fun q hq =>
      hp q _ (Nat.prime_of_mem_primeFactors hq) ((Nat.ordProj_dvd _ _).trans hf)
    _ ≤ _ := Nat.pow_le_pow_right ht hc

/-- 取 x=L^(8J)。只要求无界多个 L 上有多于 5x/L 个光滑前驱样本。 -/
def Supply (J : ℕ) : Prop :=
  ∀ M : ℕ, ∃ L ≥ M, ∃ A : Finset ℕ,
    (∀ p ∈ A, p.Prime ∧ 2 * L ^ (8 * J) < p ∧ p ≤ 5 * L ^ (8 * J) ∧ Smooth p L) ∧
    5 * L ^ (8 * J) < L * A.card

theorem unbounded (hj : 0 < J) (h : Supply J) (b : ℕ) :
    ∃ p : ℕ, p.Prime ∧ b < p.size ∧
      ∀ F : ℕ, F ∣ p - 1 → p ≤ F ^ 4 → J < F.primeFactors.card := by
  obtain ⟨L,hm,A,ha,hc⟩ := h (2 ^ b)
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hm
  have hc' : L * (5 * L ^ (8 * J)) < L ^ 2 * A.card := by
    rw [sq, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hc hl
  obtain ⟨p,hp,hpow⟩ := avoid (A := A) (by positivity : 0 < L ^ 2) (fun p hp =>
    ⟨(ha p hp).1.one_lt,(ha p hp).2.2.1,(ha p hp).2.2.2⟩) hc'
  obtain ⟨hpr,hlp,_⟩ := ha p hp
  have hx : L ^ (8 * J) < p := by omega
  refine ⟨p,hpr,Nat.lt_size.mpr (hm.trans ((Nat.le_self_pow (by omega : 8 * J ≠ 0) L).trans hx.le)),
    fun F hf hF => many (by positivity) hpow hf ?_⟩
  by_contra! hg
  have he := hF.trans (Nat.pow_le_pow_left hg 4)
  rw [← pow_mul, ← pow_mul, show 2 * (J * 4) = 8 * J by ring] at he
  exact hx.not_ge he

end BitRace.EF.Criterion.Coverage
