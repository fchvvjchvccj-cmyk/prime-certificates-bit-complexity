import Mathlib

namespace UniformPair

open Finset

/-- 排除完全幂只需要检查位长以内的指数。 -/
def NotPower (n : ℕ) : Prop :=
  ∀ e ∈ Icc 2 n.size, (Nat.nthRoot e n) ^ e ≠ n

theorem prime_notPower {n : ℕ} (h : n.Prime) : NotPower n := by
  intro e he eq
  have he2 := (mem_Icc.mp he).1
  let a := Nat.nthRoot e n
  have ha : n ≤ a := Nat.le_of_dvd (by
    by_contra! hz
    have hzero : a = 0 := by omega
    change a ^ e = n at eq
    rw [hzero, zero_pow (by omega : e ≠ 0)] at eq
    exact h.ne_zero eq.symm) (h.dvd_of_dvd_pow (show n ∣ a ^ e from eq.symm.dvd))
  have hh := Nat.pow_le_pow_left ha e
  have ht : n ^ 1 < n ^ e := Nat.pow_lt_pow_right h.one_lt (by omega)
  rw [pow_one] at ht
  exact (ht.trans_le hh).ne eq.symm

theorem other_prime {n p : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime)
    (hp : p.Prime) (hd : p ∣ n) (hnp : NotPower n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p := by
  by_contra! h
  have hs : n.primeFactors = {p} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, ?_⟩
    intro q hq
    exact h q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
  have eq := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rw [hs, prod_singleton] at eq
  let e := n.factorization p
  have el : 2 ≤ e := by
    by_contra! lt
    have ep : 0 < e := hp.factorization_pos_of_dvd (by omega) hd
    change n = p ^ e at eq
    rw [show e = 1 by omega, pow_one] at eq
    exact hc (eq.symm ▸ hp)
  have eu : e < n.size := Nat.lt_size.mpr ((Nat.pow_le_pow_left hp.two_le e).trans_eq eq.symm)
  have root : Nat.nthRoot e n = p := congrArg (Nat.nthRoot e) eq |>.trans
    (Nat.nthRoot_pow (by omega) p)
  exact hnp e (mem_Icc.mpr ⟨el, eu.le⟩) (by rw [root]; exact eq.symm)

abbrev Grid (k : ℕ) := Fin k × Fin k

def exponent (n p : ℕ) {k : ℕ} (x : Grid k) := n ^ x.1.val * p ^ x.2.val

theorem grid_inj {n p q : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hq : q.Prime) (hd : q ∣ n) (hne : q ≠ p) (k : ℕ) :
    Function.Injective (exponent n p (k := k)) := by
  have pn := hp.pos
  have nz : n ≠ 0 := by omega
  have h0 : ¬q ∣ p := fun h => (hp.eq_one_or_self_of_dvd q h).elim hq.ne_one hne
  have val (x : Grid k) : (exponent n p x).factorization q = x.1.val * n.factorization q := by
    rw [exponent, Nat.factorization_mul (pow_ne_zero _ nz) (pow_ne_zero _ hp.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h0]
  intro x y he
  have h1 : x.1.val = y.1.val :=
    Nat.mul_right_cancel (hq.factorization_pos_of_dvd nz hd)
      (by rw [← val, ← val, he])
  unfold exponent at he
  rw [h1] at he
  exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.pow_right_injective hp.two_le
    (Nat.mul_left_cancel (by positivity) he)))

/-- 把指数预算换成保证最小公倍数足够大的搜索端点。 -/
def spanBound (m : ℕ) := m + (m+6)

theorem large_lcm (m : ℕ) : 2 ^ m < Nat.lcmUpto (spanBound m) := by
  have h : spanBound m + 1 < 2 ^ (m+6) := by
    unfold spanBound
    induction m with
    | zero => decide
    | succ m => rw [show m.succ + 6 = m+6+1 by omega, pow_succ]; omega
  by_contra! bad
  have a := Chebyshev.two_pow_le_mul_lcmUpto (spanBound m)
  have b := a.trans (Nat.mul_le_mul_left _ bad)
  have c := b.trans_lt (Nat.mul_lt_mul_of_pos_right h (by positivity))
  rw [← pow_add, add_comm (m+6) m] at c
  exact lt_irrefl _ c

end UniformPair
