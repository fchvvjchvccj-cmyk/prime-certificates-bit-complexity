import Mathlib

/-!
给定一个位数，估计可同时避开多少个坏素数。这里需要每一段中的素数数量，
故保留伯特兰定理证明里最后一段素数的贡献。分段思路取自 Mathlib 的
Mathlib/NumberTheory/Bertrand.lean，原作者 Patrick Stevens、Bolton Bailey，
遵循 Apache 2.0 许可证。下界常数只为后续计数服务。
-/

namespace BitRace.EF.Criterion

open Nat Finset

/-- 位数恰为 b 的素数。 -/
def primesAt (b : ℕ) : Finset ℕ :=
  {p ∈ range (2 ^ b) | p.Prime ∧ p.size = b}

theorem mem_primesAt {b p : ℕ} : p ∈ primesAt b ↔ p.Prime ∧ p.size = b := by
  rw [primesAt, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨h.2 ▸ Nat.lt_size_self p, h⟩⟩

private theorem binom_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) *
      (2 * n) ^ (Ioc n (2 * n) |>.filter Nat.Prime).card := by
  let f := fun p => p ^ n.centralBinom.factorization p
  let S := (range (2 * n + 1)).filter Nat.Prime
  let A := S.filter (· ≤ n)
  have hP : ∏ p ∈ S, f p = n.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
    refine prod_filter_of_ne fun p _ h => ?_
    exact of_not_not fun hp => h (by simp [f, factorization_eq_zero_of_not_prime _ hp])
  have hm (p : ℕ) : f p ≤ 2 * n :=
    Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)
  have hS : S.filter (fun p => ¬p ≤ n) = (Ioc n (2 * n)).filter Nat.Prime := by
    ext p
    simp only [S, mem_filter, mem_range, mem_Ioc, not_le, Nat.lt_succ_iff]
    tauto
  rw [← hP, ← prod_filter_mul_prod_filter_not S (· ≤ n), hS]
  apply mul_le_mul'
  · rw [← prod_filter_mul_prod_filter_not A (· ≤ (2 * n).sqrt)]
    apply mul_le_mul'
    · refine (prod_le_prod (fun p _ => hm p)).trans ?_
      rw [prod_const]
      apply Nat.pow_le_pow_right (by omega)
      have hs : A.filter (· ≤ (2 * n).sqrt) ⊆ Icc 1 (2 * n).sqrt := by
        intro p hp
        obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp hp₁).1).2.one_lt.le, hp₂⟩
      simpa using card_le_card hs
    · let B := A.filter fun p => ¬p ≤ (2 * n).sqrt
      have hB : ∏ p ∈ B, f p = ∏ p ∈ B.filter (· ≤ 2 * n / 3), f p := by
        symm
        refine prod_filter_of_ne fun p hp h => ?_
        have hpn : p ≤ n := (mem_filter.mp (mem_filter.mp hp).1).2
        by_contra hbig
        exact h (by simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
          hn hpn (by omega)])
      rw [hB]
      refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h₁, h₂⟩ := mem_filter.mp (mem_filter.mp hp).1
        have hp' := (mem_filter.mp (mem_filter.mp h₁).1).2
        exact (Nat.pow_le_pow_right hp'.one_lt.le
          (Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h₂)))).trans (pow_one p).le
      · apply prod_le_prod_of_subset_of_one_le
        · intro p hp
          obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
          have h₃ := (mem_filter.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), h₃⟩
        · exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  · simpa using (prod_le_prod (s := (Ioc n (2 * n)).filter Nat.Prime)
      (f := f) (g := fun _ => 2 * n) (fun p _ => hm p))

/-- 将比平方根小的因子吸收到常数。 -/
private theorem sqrt_cost {b : ℕ} (hb : 32 ≤ b) :
    6 * b * (1 + (2 ^ b : ℕ).sqrt) ≤ 2 ^ b := by
  have he : (12 * b) ^ 2 ≤ 2 ^ b := by
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih => rw [pow_succ (2 : ℕ) b]; nlinarith
  have hs : (2 ^ b : ℕ).sqrt ^ 2 ≤ 2 ^ b := Nat.le_of_not_gt fun h =>
    (lt_irrefl _ (Nat.sqrt_lt'.mpr h))
  have hq : (1 + (2 ^ b : ℕ).sqrt) ^ 2 ≤ 4 * 2 ^ b := by
    have hp : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_two_pow
    rcases le_total 1 (2 ^ b : ℕ).sqrt with h | h <;> nlinarith
  have hc := Nat.mul_le_mul he hq
  by_contra! hn
  nlinarith only [hc, Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)]

/-- 每个充分大位数都有足够多的素数，允许从中删除一个指数稀疏的集合。 -/
theorem primesAt_many {b : ℕ} (hb : 32 ≤ b) :
    2 ^ b < 6 * b * (primesAt b).card := by
  let n := 2 ^ (b - 1)
  have h : 2 * n = 2 ^ b := by
    unfold n
    rw [← pow_succ', show (b - 1).succ = b by omega]
  have hn : 4 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b - 1 by omega)
  have hh : (Ioc n (2 * n)).filter Nat.Prime = primesAt b := by
    ext p
    rw [mem_primesAt, mem_filter, mem_Ioc, h]
    constructor
    · rintro ⟨⟨hl, hu⟩, hp⟩
      have hlt : p < 2 ^ b := hu.lt_of_ne (fun he => by
        rw [he] at hp
        have := hp.eq_one_of_pow
        omega)
      have := Nat.lt_size.mpr hl.le
      have := Nat.size_le.mpr hlt
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, hs⟩
      have hl : n ≤ p := Nat.lt_size.mp (by omega : b - 1 < p.size)
      have hlt : n < p := hl.lt_of_ne fun he => by
        rw [← he] at hp
        have := hp.eq_one_of_pow
        omega
      exact ⟨⟨hlt, (Nat.size_le.mp hs.le).le⟩, hp⟩
  have hu := binom_bound n (by omega)
  rw [hh, h] at hu
  have hp := (four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul (show n ≤ 2 ^ b by omega) hu)
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, ← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hp
  have hx := sqrt_cost hb
  simp only [mul_add, mul_one, mul_assoc] at hx ⊢
  omega

/-- 一个小于 2^e 的整数至多有 e 个不同素因子，零按空集处理。 -/
theorem factor_count {x e : ℕ} (hx : x < 2 ^ e) : x.primeFactors.card ≤ e := by
  by_cases h : x = 0
  · simp [h]
  have h₁ : 2 ^ x.primeFactors.card ≤ x := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd x))
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans hx.le)

end BitRace.EF.Criterion
