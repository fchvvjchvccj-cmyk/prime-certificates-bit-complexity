import BitRace.EF.Criterion.SingleDecision

/-! 从低位形状直接选择二幂模数。不运行找模循环和阶测试。 -/

namespace BitRace.EF.Criterion.Single.Select

open UniformPair.Single

variable {n s h b w : ℕ}

/-- s 是 n−1、n+1 中二进赋值较大的一个。 -/
def Shape (n s : ℕ) := ∃ k : ℕ, n^2 = 1 + 2^(s+1)*(2*k+1)

theorem shape_mod (res : n%8 = 3 ∨ n%8 = 5) : Shape n 2 := by
  obtain ⟨v,hv⟩ : ∃ v : ℕ, n = 8*v+3 ∨ n = 8*v+5 := ⟨n/8,by omega⟩
  rcases hv with rfl|rfl
  · exact ⟨4*v^2+3*v,by ring⟩
  · exact ⟨4*v^2+5*v+1,by ring⟩

theorem shape_side (hs : 2 ≤ s) {u : ℕ} (hu : Odd u)
    (sign : n = 2^s*u+1 ∨ n+1 = 2^s*u) : Shape n s := by
  obtain ⟨k,rfl⟩ := hu
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  let v := 2^d * (2*k+1)^2
  rw [pow_add] at sign
  rcases sign with h|h
  · refine ⟨v+k,?_⟩
    rw [h,pow_succ 2 (2+d),pow_add]
    unfold v
    ring
  · have h₁ : k+1 ≤ v := by
      have h₂ : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
      unfold v
      exact (show k+1 ≤ (2*k+1)^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ h₂)
    refine ⟨v-(k+1),?_⟩
    rw [pow_succ 2 (2+d),pow_add]
    have h₂ : n^2 + 2*(2^2*2^d*(2*k+1)) = (2^2*2^d*(2*k+1))^2 + 1 := by
      rw [← h]; ring
    have hv := Nat.sub_add_cancel h₁
    unfold v at hv ⊢
    linear_combination (norm := ring) h₂ - 2^2*2^d*2*2 * hv

theorem ladder (hs : 1 ≤ s) (shape : Shape n s) (j : ℕ) :
    ∃ k : ℕ, n^(2^(j+1)) = 1 + 2^(s+(j+1))*(2*k+1) := by
  induction j with
  | zero => simpa [Shape] using shape
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s+(j+1) by omega)
    refine ⟨k+2^d*(2*k+1)^2,?_⟩
    rw [pow_succ 2 (j+1),pow_mul,hk,show s+(j+1+1) = s+(j+1)+1 by omega,
      pow_succ 2 (s+(j+1)),hd,pow_add]
    ring

theorem dyadic_order (hs : 1 ≤ s) (shape : Shape n s) (hh : 2 ≤ h) :
    orderOf (n : ZMod (2^(s+h))) = 2^h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show 2+j = j+1+1 by omega]
  apply orderOf_eq_prime_pow
  · rw [power_one_iff]
    obtain ⟨k,hk⟩ := ladder hs shape j
    rw [hk]
    intro h
    have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h.symm
    rw [Nat.add_sub_cancel_left,show s+(j+1+1) = s+(j+1)+1 by omega,pow_succ] at dv
    have := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^(s+(j+1)))).mp dv
    omega
  · rw [power_one_iff]
    obtain ⟨k,hk⟩ := ladder hs shape (j+1)
    rw [hk]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)).symm

theorem long_of_order {r : ℕ} (great : w < orderOf (n : ZMod r)) : Long n r w := by
  intro i hi eq
  have : orderOf (n : ZMod r) ≤ i+1 := Nat.le_of_dvd (by omega)
    (orderOf_dvd_of_pow_eq_one (power_one_iff.mpr eq))
  omega


/-- 仅读 b 的位数。对模八为 3、5 的输入，模数恰为 2^(2·size(b)−1)。 -/
def headroom (b : ℕ) := 2*b.size-3
def radix (b s : ℕ) := 2^(s+headroom b)

theorem room (hb : 65 ≤ b) :
    2 ≤ headroom b ∧ limit b < 2^headroom b ∧ 2*headroom b + 4 ≤ b := by
  have low : 6 < b.size := Nat.lt_size.mpr (by omega)
  have len : 4*b.size ≤ b := by
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      by_cases small : b < 130
      · have hi : b.size ≤ 8 := Nat.size_le.mpr (by omega)
        omega
      have half := ih (b/2) (by omega) (by omega) (Nat.lt_size.mpr (by omega))
      have step : (b/2).size = b.size - 1 := by
        rw [← Nat.div2_val,← Nat.size_eq_bits_len,Nat.div2_bits_eq_tail,
          List.length_tail,Nat.size_eq_bits_len]
      omega
  have sqbound := Nat.pow_lt_pow_left (Nat.lt_size_self b) (by decide : 2 ≠ 0)
  rw [← pow_mul,show b.size*2 = headroom b + 3 by unfold headroom; omega,pow_add] at sqbound
  refine ⟨by unfold headroom; omega,?_,by unfold headroom; omega⟩
  have small : 2*(b+10)^2 ≤ 3*b^2 := by nlinarith
  unfold limit
  omega

theorem sufficient (hn : 2 ≤ n) (hb : 65 ≤ n.size) (hs : 1 ≤ s) (le : 2*s ≤ n.size)
    (odd : Odd n) (shape : Shape n s) :
    radix n.size s < n ∧ (radix n.size s).Coprime n ∧
      Long n (radix n.size s) (limit n.size) ∧
      (finish n (radix n.size s) = true ↔ n.Prime) := by
  obtain ⟨h₁,h₂,h₃⟩ := room hb
  have lt : radix n.size s < n := by
    have hh : 2^(s+headroom n.size+1) ≤ n := Nat.lt_size.mp (by omega)
    rw [pow_succ] at hh
    unfold radix
    omega
  have cop : (radix n.size s).Coprime n := (Nat.coprime_two_left.mpr odd).pow_left _
  have long : Long n (radix n.size s) (limit n.size) :=
    long_of_order (h₂.trans_eq (dyadic_order hs shape h₁).symm)
  exact ⟨lt,cop,long,finish_iff hn (by omega) (by unfold radix; positivity) lt long cop⟩

theorem fixed (hb : 65 ≤ n.size) (res : n%8 = 3 ∨ n%8 = 5) :
    radix n.size 2 ≤ 2*n.size^2 ∧
    (finish n (radix n.size 2) = true ↔ n.Prime) := by
  have low : 6 < n.size.size := Nat.lt_size.mpr (by omega)
  have small : 2^(n.size.size-1) ≤ n.size := Nat.lt_size.mp (by omega)
  have bound : radix n.size 2 ≤ 2*n.size^2 := by
    unfold radix headroom
    rw [show 2+(2*n.size.size-3) = 1+(n.size.size-1)*2 by omega,pow_add,pow_mul,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  exact ⟨bound,(sufficient (by omega) hb (by decide) (by omega) odd (shape_mod res)).2.2.2⟩

def hybrid (n : ℕ) :=
  if 65 ≤ n.size ∧ (n%8 = 3 ∨ n%8 = 5) then finish n (radix n.size 2)
  else decidePrime n

theorem hybrid_iff (n : ℕ) : hybrid n = true ↔ n.Prime := by
  rw [hybrid]
  split
  next h => exact (fixed h.1 h.2).2
  next => exact decidePrime_iff _

end BitRace.EF.Criterion.Single.Select
