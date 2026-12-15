import tools.e3.DuoXField

namespace BitRace.DualGate
open LatticeEnd
set_option exponentiation.threshold 1000
variable {n F H p q t m : ℕ}

theorem detected (pr : q.Prime) (hm : 0 < m) (e : t ∣ m) (u : q ∣ m)
    (lower : ¬ t ∣ m/q) : q^m.factorization q ∣ t := by
  have ht := Nat.pos_of_dvd_of_pos e hm
  have k : 0 < m/q := Nat.div_pos (Nat.le_of_dvd hm u) pr.pos
  apply (pr.pow_dvd_iff_le_factorization ht.ne').mpr
  by_contra! r
  apply lower
  apply (Nat.factorization_le_iff_dvd ht.ne' k.ne').mp
  intro i
  have a := (Nat.factorization_le_iff_dvd ht.ne' hm.ne').mpr e i
  rw [Nat.factorization_div u,Finsupp.tsub_apply,pr.factorization,Finsupp.single_apply]
  split
  · subst i;omega
  · omega

theorem covers {d : ℕ} (ht : 0 < t) (hm : 0 < m) (u : t ∣ m)
    (sel : ∀ q : ℕ, q.Prime → q ∣ t →
      ∃ e : ℕ, e ∣ m ∧ ¬ e ∣ m/q ∧ e ∣ d) : t ∣ d := by
  by_cases z : d=0
  · rw [z];exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd ht.ne' z).mp
  intro q
  by_cases h : q.Prime ∧ q ∣ t
  · obtain ⟨e,g,j,v⟩ := sel q h.1 h.2
    exact ((Nat.factorization_le_iff_dvd ht.ne' hm.ne').mpr u q).trans
      ((h.1.pow_dvd_iff_le_factorization z).mp ((detected h.1 hm g (h.2.trans u) j).trans v))
  rcases not_and_or.mp h with a|b
  · rw [Nat.factorization_eq_zero_of_not_prime t a];exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_dvd b];exact Nat.zero_le _

theorem capture32 (d : Data n F H) (hit : Hit n F H p) {b : ℕ}
    (vb : 290 ≤ b) (lo : 2^(b-1) ≤ n) (up : n < 2^b)
    (width : n^3 ≤ (modulus n F H)^10)
    (make : 7^7*2^21*(2^(b+(b+31)/32))^12 < (modulus n F H)^42 →
      ∀ j < 32, j*((b+31)/32) < b → Packet n (modulus n F H) 3 b ((b+31)/32) j 1) :
    n.Prime :=
  finish d hit up (by omega : 0 < (b+31)/32) (by omega : b ≤ 32*((b+31)/32))
    (make (seven vb lo (by omega) width))

/-- 对已按二进制平方执行的两侧顶层，单是最长一侧也超出全部档位。 -/
theorem lengthBarrier {b L R : ℕ} (hb : 2097152 ≤ b)
    (lo : 2^(b-1) ≤ n) (w : n^3 ≤ (L*R)^10) :
    289 < L.size ∨ 289 < R.size := by
  by_contra! bad
  have l : L ≤ 2^289 := (lt_of_not_ge (mt Nat.lt_size.mpr (not_lt.mpr bad.1))).le
  have r : R ≤ 2^289 := (lt_of_not_ge (mt Nat.lt_size.mpr (not_lt.mpr bad.2))).le
  have k := (Nat.pow_le_pow_left lo 3).trans (w.trans (Nat.pow_le_pow_left (Nat.mul_le_mul l r) 10))
  rw [← pow_add,← pow_mul,← pow_mul] at k
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k
  omega
end BitRace.DualGate
