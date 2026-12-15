import Mathlib

/-! 逐层计数。使用有向对，每对的两个方向合在一起正好是约去最大公因子后的乘积。 -/
namespace BitRace.Quart
open Finset

theorem layers (S : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) (bd : ∀ i ∈ S, a i ≤ k) :
    (∑ i ∈ S, ∑ j ∈ S, (a i - a j)) ≤ k * (S.card^2 / 4) := by
  induction k generalizing a with
  | zero =>
    simp
    intro i hi
    simp [Nat.eq_zero_of_le_zero (bd i hi)]
  | succ k ih =>
    let b := fun i => min (a i) k
    let f := fun i => if k < a i then 1 else 0
    let g := fun i => if ¬ k < a i then 1 else 0
    have e : (∑ i ∈ S, ∑ j ∈ S, (a i - a j)) =
        (∑ i ∈ S, ∑ j ∈ S, (b i - b j)) + (∑ i ∈ S, f i)*(∑ j ∈ S, g j) := by
      rw [sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := bd i hi
      have := bd j hj
      unfold f g b
      split_ifs <;> simp <;> omega
    rw [e,Nat.succ_mul]
    refine Nat.add_le_add (ih b fun _ _ => min_le_right _ _) ?_
    let u := ∑ i ∈ S, f i
    let v := ∑ i ∈ S, g i
    have h : u+v=S.card := by
      unfold u v f g
      rw [sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,card_filter_add_card_filter_not]
    change u*v ≤ _
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [← h]
    nlinarith [sq_nonneg ((u:ℤ)-v)]

def red (a b : ℕ) := a / a.gcd b
def mass (S : Finset ℕ) := ∏ a ∈ S, ∏ b ∈ S, red a b

variable {S : Finset ℕ} {L Q c a b : ℕ}

theorem redpos (ha : 0 < a) : 0 < red a b :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left _ ha)

theorem masspos (ok : ∀ i ∈ S, 0 < i) : 0 < mass S :=
  prod_pos fun i hi => prod_pos fun _ _ => redpos (ok i hi)

theorem divides (hl : 0 < L) (dv : ∀ i ∈ S, i ∣ L) : mass S ∣ L^(S.card^2/4) := by
  have ok := fun i hi => Nat.pos_of_dvd_of_pos (dv i hi) hl
  apply (Nat.factorization_le_iff_dvd (masspos ok).ne' (by positivity)).mp
  intro q
  unfold mass
  rw [Nat.factorization_prod_apply (fun i hi => (prod_pos fun j (_ : j ∈ S) =>
      (show 0 < red i j from redpos (ok i hi))).ne'),Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,mul_comm]
  refine le_trans (le_of_eq ?_) (layers S (fun a => a.factorization q) (L.factorization q)
    fun i hi => (Nat.factorization_le_iff_dvd (ok i hi).ne' hl.ne').mpr (dv i hi) q)
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.factorization_prod_apply (fun j _ => (redpos (b:=j) (ok i hi)).ne')]
  refine sum_congr rfl fun j hj => ?_
  rw [red,Nat.factorization_div (Nat.gcd_dvd_left i j),Nat.factorization_gcd
    (ok i hi).ne' (ok j hj).ne',Finsupp.tsub_apply,Finsupp.inf_apply]
  change i.factorization q - min (i.factorization q) (j.factorization q) = _
  omega

theorem gap (_ha : 0 < a) (lt : a < b) (near : c*b < (c+1)*a)
    (eq : a ≡ b [MOD Q]) (co : Q.Coprime a) :
    c*(c+1)*Q^2 < red a b * red b a := by
  let u := red a b
  let v := red b a
  let g := a.gcd b
  have gu : g*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have gv : g*v = b := by unfold g v red; rw [Nat.gcd_comm b];exact Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have uv : u < v := Nat.lt_of_mul_lt_mul_left (by rw [gu,gv]; exact lt : g*u < g*v)
  have d : Q ∣ v-u := (Nat.modEq_iff_dvd' uv.le).mp
    (Nat.ModEq.cancel_left_of_coprime (co.of_dvd_right (Nat.gcd_dvd_left a b))
      (by rw [gu,gv];exact eq))
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) d
  have w : c*v < (c+1)*u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    rw [mul_left_comm g c,gv,mul_left_comm g (c+1),gu]
    exact near
  have small : c*Q < u := by nlinarith [Nat.mul_le_mul_left c (show Q+u ≤ v by omega)]
  have large : (c+1)*Q < v := by nlinarith [show Q+u ≤ v by omega]
  change _ < u*v
  nlinarith [Nat.mul_lt_mul_of_lt_of_lt small large]

theorem lift_prod {f : ℕ → ℕ} {z : ℕ} (ne : 0 < S.card) (gt : ∀ i ∈ S, z < f i) :
    z^S.card < ∏ i ∈ S, f i := by
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self z) ne.ne') ?_
  rw [← prod_const]
  exact prod_le_prod fun i hi => gt i hi

theorem quarter (hl : 0 < L) (dv : ∀ i ∈ S, i ∣ L) (cop : Q.Coprime L)
    (many : 2 ≤ S.card) (near : ∀ i ∈ S, ∀ j ∈ S, c*j < (c+1)*i)
    (same : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD Q]) :
    (c*(c+1)*Q^2)^(S.card*(S.card-1)/2) < L^(S.card^2/4) := by
  have ok := fun i hi => Nat.pos_of_dvd_of_pos (dv i hi) hl
  let z := c*(c+1)*Q^2
  have row (i : ℕ) (hi : i ∈ S) :
      z^(S.card-1) < ∏ j ∈ S, red i j * red j i := by
    rw [← mul_prod_erase _ _ hi,show red i i = 1 by
      rw [red,Nat.gcd_self,Nat.div_self (ok i hi)],one_mul,one_mul,← card_erase_of_mem hi]
    apply lift_prod (by rw [card_erase_of_mem hi];omega)
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    rcases lt_or_gt_of_ne ne with h|h
    · rw [mul_comm]
      exact gap (ok j hj) h (near j hj i hi) (same j hj i hi) (cop.of_dvd_right (dv j hj))
    exact gap (ok i hi) h (near i hi j hj) (same i hi j hj) (cop.of_dvd_right (dv i hi))
  have e := lift_prod (by omega : 0 < S.card) row
  simp only [prod_mul_distrib] at e
  rw [prod_comm (f:=fun i j => red j i),← sq,← pow_mul,mul_comm (S.card-1)] at e
  have ev : Even (S.card*(S.card-1)) := by
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff];omega
  rw [← Nat.two_mul_div_two_of_even ev,mul_comm 2,pow_mul] at e
  exact lt_of_lt_of_le ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp e)
    (Nat.le_of_dvd (by positivity) (divides hl dv))

end BitRace.Quart
