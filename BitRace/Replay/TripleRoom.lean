import BitRace.Replay.TripleCount

/-! 显式起点。三重积计数同时适用于原短字、带标记的原始字及其蒙哥马利缩放。 -/

namespace BitRace.ShortOrder.Triples

variable {b p w : ℕ} {A : Finset ℕ} {c : ZMod p}

/-- 在 [m,2m) 给出初值，反复对半即可控制全部尾段的位数。 -/
theorem linear_size {m k j : ℕ} (hk : k*j ≤ m) (km : k ≤ m) (start : 2*m ≤ 2^j)
    (hb : m ≤ b) : k*b.size ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases small : b < 2*m
    · have hi : b.size ≤ j := Nat.size_le.mpr (small.trans_le start)
      exact (Nat.mul_le_mul_left _ hi).trans (hk.trans hb)
    by_cases zero : b = 0
    · simp [zero]
    have half := ih (b/2) (by omega) (by omega)
    have step : (b/2).size = b.size - 1 := by
      rw [← Nat.div2_val,← Nat.size_eq_bits_len,Nat.div2_bits_eq_tail,
        List.length_tail,Nat.size_eq_bits_len]
    rw [step,Nat.mul_sub,mul_one] at half
    omega

def target (b j : ℕ) := (b+1)/2 + b/j

theorem medium (hb : 2048 ≤ b) (len : b ≤ 3*w+13) :
    trade b w (target b 32) 10 447 := by
  have := linear_size (m := 2048) (j := 12) (k := 170) (by decide) (by decide) (by decide) hb
  unfold trade expense target
  omega

theorem large (hb : 131072 ≤ b) (len : b ≤ 3*w+13) :
    trade b w (target b 4) 13 8532 := by
  have := linear_size (m := 131072) (j := 18) (k := 7200) (by decide) (by decide) (by decide) hb
  unfold trade expense target
  omega

theorem medium_count (hp : p.Prime) (nz : c ≠ 0) (hb : 2048 ≤ p.size)
    (len : p.size ≤ 3*w+13) (room : 2*(w+4) ≤ p.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^target p.size 32) :
    2*p.size*A.card < 2^w := by
  refine count hp nz room small bad ?_ (medium hb len)
  rw [pow_add]
  exact (tau_tenth (p-1)).trans (Nat.mul_le_mul_left _
    ((Nat.sub_le p 1).trans (Nat.lt_size_self _).le))

theorem large_count (hp : p.Prime) (nz : c ≠ 0) (hb : 131072 ≤ p.size)
    (len : p.size ≤ 3*w+13) (room : 2*(w+4) ≤ p.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^target p.size 4) :
    2*p.size*A.card < 2^w := by
  refine count hp nz room small bad ?_ (large hb len)
  rw [pow_add]
  exact (tau_thirteen (p-1)).trans (Nat.mul_le_mul_left _
    ((Nat.sub_le p 1).trans (Nat.lt_size_self _).le))

theorem ordinary (hb : 2048 ≤ b) :
    b ≤ 3*WordScan.width b+13 ∧ 2*(WordScan.width b+4) ≤ b := by
  unfold WordScan.width
  omega

theorem shorter (hb : 2048 ≤ b) :
    b ≤ 3*(b/3-3)+13 ∧ 2*(b/3-3+4) ≤ b := by omega

end BitRace.ShortOrder.Triples
