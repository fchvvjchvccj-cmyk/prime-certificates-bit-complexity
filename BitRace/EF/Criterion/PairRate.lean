import BitRace.EF.Criterion.ShortProducts

/-! 两个短数的乘积给出 2048 位起的统一失败界。
    无须外加素因子分布条件，也不用在机器上枚举这些数对。 -/

namespace BitRace.EF.Criterion.Tuples

open Finset LargeOrder

def taxBits (b : ℕ) := (277+b+7)/8

variable {b w p : ℕ} {A : Finset ℕ}

theorem pair_room (hb : 2048 ≤ b) (hw : w = Slim.width b) :
    (w+1)*2 < b ∧
    taxBits b*2 + taxBits ((w+1)*2) + radius b + (b.size+3)*2 ≤ w*2 := by
  have hs : b.size ≤ b/128 := by
    have hh (j : ℕ) (h : 16 ≤ j) : 128 * (j + 1) ≤ 2^j := by
      induction j,h using Nat.le_induction with
      | base => decide
      | succ j _ ih => rw [pow_succ]; omega
    exact Nat.size_le.mpr (lt_of_lt_of_le (by omega) (hh (b/128) (by omega)))
  unfold taxBits radius
  unfold Slim.width at hw
  omega

theorem pair_rate [NeZero p] (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = Slim.width p.size)
    (c : (ZMod p)ˣ) (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < 2^(w+1))
    (roots : ∀ x ∈ A, ∃ d ∈ shortOrders p (p-1), ((x : ZMod p) * c.val)^d = 1) :
    A.card * (8*p.size) ≤ 2^w := by
  obtain ⟨h₁,h₂⟩ := pair_room hb hw
  have hn := hp.two_le
  have hfit : (2^(w+1))^(1+1) ≤ p := by rw [← pow_mul]; exact Nat.lt_size.mp h₁
  have ht : (p-1).divisors.card ≤ 2^taxBits p.size :=
    DivisorBound.uniform (by omega) ((Nat.sub_le _ _).trans_lt (Nat.lt_size_self _))
  have hc := family_bound (m := p-1) (u := 1) (C := 2^taxBits ((w+1)*2))
    hp c (by omega) (by decide) pos bound
    (fun x hx => by simpa only [one_mul] using roots x hx) hfit
    (fun j hj hj' => DivisorBound.uniform hj (by rwa [pow_mul]))
  rw [one_mul, pow_one] at hc
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have hs : 8*p.size ≤ 2^(p.size.size+3) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_right 8 (Nat.lt_size_self _).le
  rw [mul_pow,← pow_mul]
  apply (Nat.mul_le_mul
    (hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2))) (Nat.pow_le_pow_left hs 2)).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rate (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = Slim.width p.size)
    (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < 2^(w+1))
    (bad : ∀ x ∈ A, ¬ Pass p x) : A.card*(8*p.size) ≤ 2^w := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : 2^(w+1) ≤ p := Nat.lt_size.mp (by have := (pair_room hb hw).1; omega)
  apply pair_rate hp hb hw 1 pos bound
  intro x h
  simpa only [Units.val_one,mul_one] using
    direct_root hp (pos x h) ((bound x h).trans_le hx) (bad x h)

theorem rate_words (hp : p.Prime) (hb : 2048 ≤ p.size) (hw : w = Slim.width p.size) :
    (misses p w).card * (8*p.size) ≤ 2^w := by
  classical
  let f (i : Word w) := i.val + 1
  have hf : Function.Injective f := fun _ _ h => Fin.ext (Nat.succ.inj h)
  rw [← card_image_of_injective _ hf]
  apply rate hp hb hw
  · intro x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact Nat.succ_pos _
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact lt_of_le_of_lt i.isLt (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2

end BitRace.EF.Criterion.Tuples
