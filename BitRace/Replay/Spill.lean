import BitRace.Replay.Moment

/-! 允许产品超过模数。商的位数和所有分裂深度逐一计费，指数及商界只用于证明。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r D k j t : ℕ} {A : Finset ℕ} {c : ZMod p}

variable {u s : ℕ}

def spill (b w k : ℕ) := (w+4)*k+1-b
def tariff (b r : ℕ) := 2+(b-1).size+r

structure Coupon (b w r D h k j t u : ℕ) : Prop where
  lo : 2^h ≤ k
  hi : k ≤ 2^(h+1)
  cover : 2*(w+4) ≤ 2^u
  moment : tariff b r + 4 + u*(2^j-1) ≤ t*j
  save : tariff b r*k + (t*depthSum h k + (spill b w k + D)) ≤ w*k

theorem tariff_bound (b r : ℕ) : 4*b*2^r ≤ 2^tariff b r := by
  have h := Nat.lt_size_self (b-1)
  rw [tariff,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem bulky (a : Coupon b w r D h k j t u)
    (small : ∀ x ∈ A, x < 2^(w+4)) (big : ∀ x ∈ A, 2^t < x.divisors.card) :
    4*b*2^r*A.card ≤ 2^w := by
  have bound : (2^t)^j*A.card ≤ 2^(w+4)*(2^u)^(2^j-1) := by
    calc
      _ = ∑ _x ∈ A, (2^t)^j := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ x ∈ A, x.divisors.card^j :=
        sum_le_sum (fun x hx => Nat.pow_le_pow_left (big x hx).le _)
      _ ≤ moment (w+4) j :=
        sum_le_sum_of_subset (fun x hx => mem_range.mpr (small x hx))
      _ ≤ _ := (moment_le j _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.cover _))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2^t)^j)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul (tariff_bound b r) bound).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := a.moment; omega)

theorem slim (a : Coupon p.size w r d.size h k j t u) (hp : p.Prime)
    (hd : 0 < d) (nz : c ≠ 0) (obj : Light p d (2^(w+4)) (2^t) c A) :
    4*p.size*2^r*A.card < 2^w := by
  let : Fact p.Prime := ⟨hp⟩
  have fit : (2^(w+4))^k ≤ 2^spill p.size w k*p := by
    have pos := Nat.size_pos.mpr hp.pos
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.lt_size.mp (show p.size-1 < p.size by omega)))
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold spill; omega
  obtain ⟨g,m⟩ := obj.balanced a.lo a.hi
  have l := g.residues hp hd (pow_ne_zero _ nz) fit
  have gain : (4*p.size*2^r*A.card)^k < (2^w)^k := by
    rw [mul_pow]
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (tariff_bound p.size r) _) (m.trans
      (Nat.mul_le_mul_left _ l)))
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self d) (by positivity)) (by positivity))
      (by positivity))
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) a.save
  exact lt_of_not_ge fun hn => gain.not_ge (Nat.pow_le_pow_left hn _)

theorem spill_rate (a : Coupon p.size w r d.size h k j t u) (hp : p.Prime)
    (hd : 0 < d) (nz : c ≠ 0) (small : ∀ x ∈ A, 0<x ∧ x < 2^(w+4))
    (lost : ∀ x ∈ A, ((x : ZMod p)*c)^d = 1) :
    2*p.size*2^r*A.card < 2^w := by
  let ok (x : ℕ) := x.divisors.card ≤ 2^t
  have g := slim (A := A.filter ok) a hp hd nz
    ⟨fun _ hx => small _ (mem_filter.mp hx).1,fun _ hx => (mem_filter.mp hx).2,
      fun _ hx => lost _ (mem_filter.mp hx).1⟩
  have b := bulky (A := A.filter (fun x => ¬ ok x)) a
    (fun _ hx => (small _ (mem_filter.mp hx).1).2) (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not ok,mul_add]
  rw [mul_assoc 4,mul_assoc 4] at g b
  rw [mul_assoc 2,mul_assoc 2,mul_assoc 2]
  omega

end BitRace.ShortOrder.Triples
