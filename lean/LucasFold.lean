import LucasHeight

/-! 完整交付和仅在末端恢复的差异。第一条折叠允许合数，第二组只用于素数制证侧。 -/
namespace LucasFold

theorem period {R : Type*} [Monoid R] (x : R) (m a : ℕ) (hm : x^m = 1) :
    x^a = x^(a%m) := by
  calc
    x^a = x^(a%m+m*(a/m)) := by rw [Nat.mod_add_div]
    _ = x^(a%m) := by rw [pow_add,pow_mul,hm,one_pow,mul_one]

theorem ones (b : ℕ) :
    (2 : ZMod (2^b-1))^b = 1 := by
  have h := ZMod.natCast_self (2^b-1)
  rw [Nat.cast_sub (show 1 ≤ 2^b by exact Nat.one_le_two_pow),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] at h
  exact sub_eq_zero.mp h

theorem compact (b j L : ℕ) :
    ((2 : ZMod (2^b-1))^j)^(2^L) = 2^((j*(2^L%b))%b) := by
  rw [← pow_mul,period _ b _ (ones b)]
  rw [Nat.mul_mod_mod]

theorem near {p : ℕ} [Fact p.Prime] (z : ZMod p) (b c : ℕ) (eq : 2^b=p+c) :
    z^(2^b)=z^(c+1) := by
  rw [eq,pow_add,ZMod.pow_card,pow_succ,mul_comm]

theorem line {p : ℕ} [Fact p.Prime] {L : Type*} [CommRing L] [CharP L p]
    (x z y : L) (hz : z^p=z) (dir : x^p=y) : (x+z)^p=y+z := by
  rw [add_pow_char,dir,hz]

/-- 短字执行的一个数值上界，不包括任何后继。 -/
theorem sparseCost (b h : ℕ) (small : 1024*h ≤ b) (sq : h*h ≤ b) :
    64*(b*h+h^3) ≤ b^2 := by
  have u := Nat.mul_le_mul_right h sq
  have v := Nat.mul_le_mul_left b small
  nlinarith

end LucasFold
