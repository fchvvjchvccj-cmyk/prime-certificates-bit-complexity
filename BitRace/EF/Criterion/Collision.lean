import BitRace.EF.Criterion.Density

/-! 用等式两侧之差的素因子计数。平方消去符号，允许短码表示分数。 -/

namespace BitRace.EF.Criterion

open Nat

/-- 短码解释为 ±x/y。这个条件还放宽了 y 与 p 互素的要求。 -/
def Represents (p a e : ℕ) (r : ℕ × ℕ) : Prop :=
  (a ^ e * r.2) ^ 2 ≡ r.1 ^ 2 [MOD p]

/-- 固定底数、公开的指数或余数、解码结果后，坏素数必须落在一个固定素因子集里。
    reverse 为真时用费马同余从低端的余数 k 反推。 -/
def collision (reverse : Bool) (a D k : ℕ) (r : ℕ × ℕ) : Finset ℕ :=
  if reverse then (Nat.dist ((r.1 ^ D * a ^ k) ^ 2) ((r.2 ^ D) ^ 2)).primeFactors
  else (Nat.dist ((a ^ k * r.2) ^ 2) (r.1 ^ 2)).primeFactors

private theorem factors_of_equality {p x y : ℕ} (hp : p.Prime)
    (he : x ^ 2 ≡ y ^ 2 [MOD p]) (hd : x ≠ y) :
    p ∈ (Nat.dist (x ^ 2) (y ^ 2)).primeFactors := by
  rw [Nat.mem_primeFactors]
  rcases lt_or_gt_of_ne hd with h | h
  · have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [Nat.dist_eq_sub_of_le hh.le]
    exact ⟨hp, (Nat.modEq_iff_dvd' hh.le).mp he, by omega⟩
  · have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [Nat.dist_eq_sub_of_le_right hh.le]
    exact ⟨hp, (Nat.modEq_iff_dvd' hh.le).mp he.symm, by omega⟩

private theorem dist_bound {x y z : ℕ} (hx : x < 2 ^ z) (hy : y < 2 ^ z) :
    (Nat.dist (x ^ 2) (y ^ 2)).primeFactors.card ≤ z * 2 := by
  apply factor_count
  rw [pow_mul]
  have := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
  have := Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)
  rcases le_total (x ^ 2) (y ^ 2) with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right h]; omega

/-- 只用整数位长控制坏素数个数，和求这些整数要付多少机器步无关。 -/
theorem collision_card {b a D k : ℕ} {r : ℕ × ℕ} (rev : Bool)
    (ha : a < 2 ^ b) (hd : 0 < D) (hk : k ≤ D)
    (hx : r.1 < 2 ^ (2 * b)) (hy : r.2 < 2 ^ (2 * b)) :
    (collision rev a D k r).card ≤ 6 * b * D := by
  have ha' : a ^ k ≤ 2 ^ (b * D) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ha.le k).trans (Nat.pow_le_pow_right (by positivity) hk)
  have hx' : r.1 ^ D < 2 ^ (2 * b * D) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hx hd.ne'
  have hy' : r.2 ^ D < 2 ^ (2 * b * D) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hy hd.ne'
  have h₁ : 2 * b ≤ 2 * b * D := Nat.le_mul_of_pos_right _ hd
  have h₂ : 2 ^ (2 * b * D) ≤ (2 : ℕ) ^ (3 * b * D) :=
    Nat.pow_le_pow_right (by decide) (by nlinarith)
  rw [show 6 * b * D = 3 * b * D * 2 by ring]
  cases rev
  · apply dist_bound
    · have h := Nat.mul_lt_mul_of_le_of_lt ha'
        (hy.trans_le (Nat.pow_le_pow_right (by decide) h₁)) (by positivity)
      rwa [← pow_add, show b * D + 2 * b * D = 3 * b * D by ring] at h
    · exact hx.trans_le ((Nat.pow_le_pow_right (by decide) h₁).trans h₂)
  · apply dist_bound
    · have h := Nat.mul_lt_mul_of_lt_of_le hx' ha' (by positivity)
      rwa [← pow_add, show 2 * b * D + b * D = 3 * b * D by ring] at h
    · exact hy'.trans_le h₂

theorem forward_hit {p a b D k : ℕ} {r : ℕ × ℕ}
    (hp : p.Prime) (ha : 2 ≤ a) (hk : 2 * b ≤ k)
    (hx : r.1 < 2 ^ (2 * b)) (hy : 0 < r.2) (he : Represents p a k r) :
    p ∈ collision false a D k r := by
  apply factors_of_equality hp he
  exact ne_of_gt (hx.trans_le (((Nat.pow_le_pow_right (by decide) hk).trans
    (Nat.pow_le_pow_left ha k)).trans (Nat.le_mul_of_pos_right _ hy)))

/-- 整数等式会强迫 D 整除 k 乘上底数的一个非零素因子重数。 -/
private theorem exponent_dvd {a x y D k q : ℕ} (ha : 0 < a) (hy : 0 < y) (hd : 0 < D)
    (he : x ^ D * a ^ k = y ^ D) : D ∣ k * a.factorization q := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne', zero_mul] at he
    exact (Nat.pow_pos hy).ne he
  have he' := congrArg (fun n : ℕ => n.factorization q) he
  simp only [Nat.factorization_mul (pow_ne_zero D hx) (pow_ne_zero k ha.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he'
  apply (Nat.dvd_add_right (dvd_mul_right D (x.factorization q))).mp
  rw [he']
  exact dvd_mul_right _ _

/-- 去掉 p ≡ 1 (mod 2^m) 后，即使分数有相消因子，反向的整数等式也不可能成立。 -/
private theorem not_exact {p a x y i m : ℕ} (hp : p.Prime) (h₂ : ¬ 2 ^ m ∣ p - 1)
    (hi : 2 * m ≤ i) (ha : 2 ≤ a) (hu : a < 2 ^ (128 * m))
    (hm : 128 * m < 2 ^ m) (hy : 0 < y) :
    x ^ (2 ^ i) * a ^ ((p - 1) % 2 ^ i) ≠ y ^ (2 ^ i) := by
  intro he
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have ha₀ : 0 < a := by omega
  have hq₀ := hq.factorization_pos_of_dvd ha₀.ne' hqa
  have hq₁ : a.factorization q ≤ 128 * m :=
    Nat.factorization_le_of_le_pow (hu.le.trans (Nat.pow_le_pow_left hq.two_le _))
  have hd := exponent_dvd (q := q) ha₀ hy (by positivity) he
  have hd' : 2 ^ i ∣ (p - 1) * a.factorization q := by
    conv_rhs => lhs; rw [← Nat.div_add_mod (p - 1) (2 ^ i)]
    rw [add_mul, mul_assoc]
    exact dvd_add (dvd_mul_right _ _) hd
  have hp₀ : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hp₁ : (p - 1).factorization 2 < m := by
    by_contra! h
    exact h₂ ((Nat.pow_dvd_pow _ h).trans (Nat.ordProj_dvd _ _))
  have hq₂ : (a.factorization q).factorization 2 ≤ m :=
    Nat.factorization_le_of_le_pow (hq₁.trans hm.le)
  have hf := (Nat.factorization_le_iff_dvd
    (show (2 : ℕ) ^ i ≠ 0 by positivity) (Nat.mul_pos hp₀ hq₀).ne').mpr hd' 2
  simp only [Nat.factorization_mul hp₀.ne' hq₀.ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization,
    Finsupp.single_eq_same, mul_one] at hf
  omega

theorem reverse_hit {p a i m : ℕ} {r : ℕ × ℕ} (hp : p.Prime) (h₂ : ¬ 2 ^ m ∣ p - 1)
    (hi : 2 * m ≤ i) (ha : 2 ≤ a) (hap : a < p) (hu : a < 2 ^ (128 * m))
    (hm : 128 * m < 2 ^ m) (hy : 0 < r.2)
    (he : Represents p a ((p - 1) / 2 ^ i) r) :
    p ∈ collision true a (2 ^ i) ((p - 1) % 2 ^ i) r := by
  apply factors_of_equality hp _ (not_exact hp h₂ hi ha hu hm hy)
  have : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := fun h =>
    hap.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hf : a ^ (p - 1) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one hne
  unfold Represents at he
  have h₁ := (he.symm.pow (2 ^ i)).mul_right ((a ^ ((p - 1) % 2 ^ i)) ^ 2)
  rw [← pow_mul, mul_comm 2 (2 ^ i), pow_mul, ← mul_pow] at h₁
  refine h₁.trans ?_
  rw [← pow_mul, mul_comm 2 (2 ^ i), pow_mul, ← mul_pow,
    mul_pow _ r.2 (2 ^ i), ← pow_mul a _ (2 ^ i), mul_right_comm, ← pow_add,
    mul_comm ((p - 1) / 2 ^ i) (2 ^ i), Nat.div_add_mod]
  simpa using (hf.mul_right (r.2 ^ (2 ^ i))).pow 2

end BitRace.EF.Criterion
