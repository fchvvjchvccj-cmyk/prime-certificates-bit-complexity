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

theorem exponent_bound {n p k : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (x : Grid (k+1)) : exponent n p x ≤ 2 ^ (n.size * (k+k)) := by
  have pn := hp.pos
  have h : p ≤ n := Nat.le_of_dvd (by omega) hd
  rw [pow_mul, pow_add]
  exact Nat.mul_le_mul
    ((Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_of_lt_succ x.1.isLt)).trans
      (Nat.pow_le_pow_left (Nat.size_le.mp le_rfl).le k))
    ((Nat.pow_le_pow_right pn (Nat.le_of_lt_succ x.2.isLt)).trans
      (Nat.pow_le_pow_left (h.trans (Nat.size_le.mp le_rfl).le) k))

/-- 把所有非零差相乘。若每个小模数都出现碰撞，最小公倍数会超过该乘积。 -/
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

def Separates {ι : Type} (f : ι → ℕ) (r : ℕ) :=
  Function.Injective (fun x => Nat.mod (f x) r)

theorem separate {ι : Type} [Fintype ι] (f : ι → ℕ) (hf : Function.Injective f)
    (s : ℕ) (hb : ∀ i, f i ≤ 2 ^ s) :
    ∃ r, 1 ≤ r ∧ r ≤ spanBound (s * (Fintype.card ι * Fintype.card ι)) ∧ Separates f r := by
  classical
  let d := fun t : ι × ι => if f t.1 < f t.2 then f t.2 - f t.1 else 1
  let m := s * (Fintype.card ι * Fintype.card ι)
  have pos : 0 < ∏ t, d t := by
    apply prod_pos
    intro t _
    dsimp [d]
    split <;> omega
  have small : (∏ t, d t) ≤ 2 ^ m := by
    calc
      _ ≤ ∏ _ : ι × ι, 2 ^ s := by
        apply prod_le_prod
        intro t _
        dsimp [d]
        split
        · exact (Nat.sub_le _ _).trans (hb t.2)
        · exact Nat.one_le_pow _ _ (by decide)
      _ = _ := by simp [m, pow_mul]
  by_contra! h
  apply (large_lcm m).not_ge
  refine (Nat.le_of_dvd pos ?_).trans small
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
  have fail := h r hr1 hr2
  unfold Separates Function.Injective at fail
  push Not at fail
  obtain ⟨x, y, he, ne⟩ := fail
  have aux (i j : ι) (lt : f i < f j) (eq : f i ≡ f j [MOD r]) : r ∣ ∏ t, d t := by
    apply dvd_trans _ (dvd_prod_of_mem d (mem_univ (i,j)))
    simpa only [d, ite_eq_left lt] using (Nat.modEq_iff_dvd' lt.le).mp eq
  exact (lt_or_gt_of_ne (hf.ne ne)).elim (fun lt => aux x y lt he) (fun lt => aux y x lt he.symm)

theorem grid_card {n p k r : ℕ} (hr : 0 < r)
    (h : Separates (exponent n p (k := k)) r) : k * k ≤ r := by
  let f : Grid k → Fin r := fun x => ⟨_, Nat.mod_lt (exponent n p x) hr⟩
  have hf : Function.Injective f := fun _ _ he => h (congrArg Fin.val he)
  simpa [Grid] using Fintype.card_le_of_injective f hf

theorem grid_mono {n p a b r : ℕ} (le : a ≤ b)
    (h : Separates (exponent n p (k := b)) r) :
    Separates (exponent n p (k := a)) r := by
  let up : Grid a → Grid b := fun x => (Fin.castLE le x.1, Fin.castLE le x.2)
  intro x y eq
  have e : up x = up y := h eq
  exact Prod.ext (Fin.ext (congrArg (fun u => u.1.val) e))
    (Fin.ext (congrArg (fun u => u.2.val) e))

/-- 找到刚好仍没有碰撞的最大正方形，下一层提供使幂相等的两个指数。 -/
theorem last_square {n p a r : ℕ} (hr : 0 < r) (ha : 0 < a)
    (h : Separates (exponent n p (k := a)) r) :
    ∃ k, a ≤ k ∧ k*k ≤ r ∧ Separates (exponent n p (k := k)) r ∧
      ∃ x y : Grid (k+1), x ≠ y ∧ exponent n p x ≡ exponent n p y [MOD r] := by
  classical
  have bad : ∃ k, ¬Separates (exponent n p (k := k+1)) r := by
    refine ⟨r, fun hs => ?_⟩
    have := grid_card hr hs
    nlinarith
  let k := Nat.find bad
  have fail : ¬Separates (exponent n p (k := k+1)) r := Nat.find_spec bad
  have le : a ≤ k := le_of_not_gt (fun lt => fail (grid_mono lt h))
  have hs : Separates (exponent n p (k := k)) r := by
    have prev : ¬¬ Separates (exponent n p (k := (k-1)+1)) r :=
      Nat.find_min bad (show k-1 < k by omega)
    rwa [not_not, Nat.sub_add_cancel (show 1 ≤ k by omega)] at prev
  refine ⟨k, le, grid_card hr hs, hs, ?_⟩
  unfold Separates Function.Injective at fail
  push Not at fail
  obtain ⟨x,y,eq,ne⟩ := fail
  exact ⟨x,y,ne,eq⟩

def side (b : ℕ) := 2*b + 2

def limit (b : ℕ) :=
  let a := side b
  spanBound (b * (a+a) * ((a*a)*(a*a)))

theorem choose_modulus {n p q : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (hq : q.Prime) (hdq : q ∣ n) (hne : q ≠ p) :
    ∃ r, 1 ≤ r ∧ r ≤ limit n.size ∧ Separates (exponent n p (k := side n.size)) r := by
  let a := side n.size
  have bound (x : Grid a) : exponent n p x ≤ 2 ^ (n.size * (a+a)) :=
    exponent_bound hn hp hd (x.1.castSucc, x.2.castSucc)
  simpa [Grid, limit, a] using separate _ (grid_inj hn hp hq hdq hne a) _ bound

end UniformPair
