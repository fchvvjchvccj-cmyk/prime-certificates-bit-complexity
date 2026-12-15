import BitRace.EF.Criterion.SmoothRange

/-! 若全部素因子都是 p，模 n 的 n−1 次单位根在模 p 下仍互异。
    用小素数的互素分子、分母制造更多根，强制另一个不同素因子存在。 -/

namespace BitRace.EF.Criterion.Smooth

open Finset

abbrev Ratio := Σ _ : Finset ℕ, Finset ℕ

def ratios (H k : ℕ) : Finset Ratio :=
  ((pool H).powersetCard k).sigma (fun A => ((pool H) \ A).powersetCard k)

def amount (A : Finset ℕ) := ∏ q ∈ A, q
def value (n : ℕ) (z : Ratio) := amount z.1 * (amount z.2)^(n-2)

variable {n p H k m x y : ℕ} {A B : Finset ℕ} {z w : Ratio}

theorem card_ratios (H k : ℕ) :
    (ratios H k).card = ((pool H).card.choose k)*(((pool H).card-k).choose k) := by
  rw [ratios,card_sigma]
  apply Eq.trans (sum_congr (s₂ := (pool H).powersetCard k)
    (g := fun _ => ((pool H).card-k).choose k) rfl ?_)
  · rw [sum_const,smul_eq_mul,card_powersetCard]
  intro A hA
  obtain ⟨ha,hk⟩ := mem_powersetCard.mp hA
  rw [card_powersetCard,card_sdiff_of_subset ha,hk]

theorem mem_ratios (hz : z ∈ ratios H k) :
    z.1 ⊆ pool H ∧ z.2 ⊆ pool H ∧ z.1.card = k ∧ z.2.card = k ∧
    (amount z.1).Coprime (amount z.2) := by
  obtain ⟨ha,hb⟩ := mem_sigma.mp hz
  obtain ⟨hx,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨hy,hd⟩ := mem_powersetCard.mp hb
  refine ⟨hx,hy.trans sdiff_subset,hc,hd,?_⟩
  apply Nat.coprime_prod_left_iff.mpr
  intro x h₁
  apply Nat.coprime_prod_right_iff.mpr
  intro y h₂
  obtain ⟨hy',ne⟩ := mem_sdiff.mp (hy h₂)
  exact (Nat.coprime_primes (mem_pool.mp (hx h₁)).1 (mem_pool.mp hy').1).mpr
    (fun eq => ne (eq ▸ h₁))

theorem size_amt (h : A ⊆ pool H) (hk : A.card = k) :
    0 < amount A ∧ amount A ≤ H^k := by
  refine ⟨prod_pos fun q hq => (mem_pool.mp (h hq)).1.pos,?_⟩
  rw [← hk,← prod_const]
  exact prod_le_prod fun q hq => (mem_pool.mp (h hq)).2

theorem recover (h : A ⊆ pool H) : (amount A).primeFactors = A :=
  Nat.primeFactors_prod (fun _ hx => (mem_pool.mp (h hx)).1)

theorem cancel (hz : z ∈ ratios H k) (hw : w ∈ ratios H k)
    (e : amount z.1 * amount w.2 = amount w.1 * amount z.2) : z = w := by
  obtain ⟨ha,hb,hc,hd,hcop⟩ := mem_ratios hz
  obtain ⟨ha',hb',hc',hd',hcop'⟩ := mem_ratios hw
  have e₁ : amount z.1 = amount w.1 := Nat.dvd_antisymm
    (hcop.dvd_of_dvd_mul_right (e ▸ dvd_mul_right _ _))
    (hcop'.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right _ _))
  have e₂ : amount w.2 = amount z.2 := Nat.mul_left_cancel (size_amt ha hc).1
    (by rwa [← e₁] at e)
  have hx := (recover ha).symm.trans ((congrArg Nat.primeFactors e₁).trans (recover ha'))
  have hy := (recover hb').symm.trans ((congrArg Nat.primeFactors e₂).trans (recover hb))
  exact Sigma.ext hx (heq_of_eq hy.symm)

def Witnesses (n H : ℕ) := ∀ q ∈ pool H, q^(n-1) ≡ 1 [MOD n]

theorem root (h : Witnesses n H) (ha : A ⊆ pool H) : (amount A)^(n-1) ≡ 1 [MOD n] := by
  rw [amount,← prod_pow]
  exact (Nat.ModEq.prod (fun q hq => h q (ha hq))).trans (by simp [Nat.ModEq])

theorem unit (h : Witnesses n H) (hz : z ∈ ratios H k) : (value n z)^(n-1) ≡ 1 [MOD n] := by
  obtain ⟨ha,hb,_⟩ := mem_ratios hz
  rw [value,mul_pow,pow_right_comm (amount z.2)]
  simpa using (root h ha).mul ((root h hb).pow (n-2))

theorem clear (hn : 2 ≤ n) (h : Witnesses n H) (hz : z ∈ ratios H k) :
    value n z * amount z.2 ≡ amount z.1 [MOD n] := by
  rw [value,mul_assoc,← pow_succ,show n-2+1 = n-1 by omega]
  simpa using (root h (mem_ratios hz).2.1).mul_left (amount z.1)

theorem value_inj (hn : 2 ≤ n) (h : Witnesses n H) (fit : H^(k+k) < n)
    (hz : z ∈ ratios H k) (hw : w ∈ ratios H k)
    (e : value n z ≡ value n w [MOD n]) : z = w := by
  obtain ⟨ha,hb,hc,hd,_⟩ := mem_ratios hz
  obtain ⟨ha',hb',hc',hd',_⟩ := mem_ratios hw
  rw [pow_add] at fit
  apply cancel hz hw
  apply Nat.ModEq.eq_of_lt_of_lt _
    ((Nat.mul_le_mul (size_amt ha hc).2 (size_amt hb' hd').2).trans_lt fit)
    ((Nat.mul_le_mul (size_amt ha' hc').2 (size_amt hb hd).2).trans_lt fit)
  calc
    _ ≡ value n z * amount z.2 * amount w.2 [MOD n] := (clear hn h hz).symm.mul_right _
    _ ≡ value n w * amount z.2 * amount w.2 [MOD n] := (e.mul_right _).mul_right _
    _ = value n w * amount w.2 * amount z.2 := by ring
    _ ≡ _ [MOD n] := (clear hn h hw).mul_right _

/-- 在模 n 的单位根中，如果所有素因子上都等于 1，且次数与 n 互素，
    则几何和与 n 互素，故该根本身就是 1。 -/
theorem lift_one (hn : 2 ≤ n) (hu : x^(n-1) ≡ 1 [MOD n])
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → x ≡ 1 [MOD p]) : x ≡ 1 [MOD n] := by
  have hx : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega,zero_pow (by omega)] at hu
    have := hu.eq_of_lt_of_lt (by omega) (by omega)
    contradiction
  let S := ∑ i ∈ range (n-1), x ^ i
  have cop : n.Coprime S := by
    apply Nat.coprime_of_dvd
    intro d hd hv hs
    have he : S ≡ n-1 [MOD d] := by
      calc
        S ≡ ∑ i ∈ range (n-1), 1 ^ i [MOD d] := Nat.ModEq.sum (fun i _ => (hall d hd hv).pow i)
        _ = n-1 := by simp
    have h₀ : d ∣ n-1 := (he.dvd_iff (dvd_refl _)).mp hs
    exact hd.not_dvd_one ((Nat.dvd_sub hv h₀) |>.trans (dvd_of_eq (by omega)))
  have he : S * (x - 1) + 1 = x ^ (n-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ x from hx)] using geom_sum_mul_add (x - 1) (n-1)
  have hd : n ∣ x ^ (n-1) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp hu.symm
  rw [← he,Nat.add_sub_cancel] at hd
  exact ((Nat.modEq_iff_dvd' hx).mpr (cop.dvd_of_dvd_mul_left hd)).symm

theorem lift_equal (hn : 2 ≤ n) (hx : x^(n-1) ≡ 1 [MOD n])
    (hy : y^(n-1) ≡ 1 [MOD n])
    (hall : ∀ p : ℕ, p.Prime → p ∣ n → x ≡ y [MOD p]) : x ≡ y [MOD n] := by
  have h : (x*y^(n-2))^(n-1) ≡ 1 [MOD n] := by
    rw [mul_pow,pow_right_comm y]
    simpa using hx.mul (hy.pow (n-2))
  have he := lift_one hn h fun d hd hv => by
    apply ((hall d hd hv).mul_right _).trans
    rw [← pow_succ',show n-2+1 = n-1 by omega]
    exact hy.of_dvd hv
  have hh := he.mul_right y
  rw [one_mul,mul_assoc,← pow_succ,show n-2+1 = n-1 by omega] at hh
  exact (show x ≡ x*y^(n-1) [MOD n] by simpa using hy.symm.mul_left x).trans hh

/-- 实际只需检查 n−1 次幂。分数不参与制证和核验。 -/
theorem separates (hn : 2 ≤ n) (h : Witnesses n H) (fit : H^(k+k) < n)
    (big : p < (ratios H k).card) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p := by
  by_contra! same
  have small : (ratios H k).card ≤ (range p).card := by
    by_cases hp : 0 < p
    · apply card_le_card_of_injOn (fun z => value n z % p)
      · intro z _
        exact mem_range.mpr (Nat.mod_lt _ hp)
      intro z hz w hw e
      apply value_inj hn h fit hz hw
      apply lift_equal hn (unit h hz) (unit h hw)
      intro q hq hd
      rw [same q hq hd]
      exact e
    · have hf := Nat.minFac_prime (show n ≠ 1 by omega)
      have := same _ hf (Nat.minFac_dvd _)
      have := hf.pos
      omega
  rw [card_range] at small
  omega

theorem other (hn : 2 ≤ n) (hb : 2^20 ≤ n.size) (hc : ¬ n.Prime)
    (h : Witnesses n (cutoff n.size)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ n.minFac := by
  obtain ⟨fit,big⟩ := capacity hn hb rfl rfl rfl
  apply separates hn h fit
  rw [card_ratios]
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.minFac_sq_le_self (by omega) hc).trans_lt big)

end BitRace.EF.Criterion.Smooth
