import BitRace.Replay.DivisorBound
import BitRace.EF.Criterion.Universal
import BitRace.WordMachine

/-! Count short bases of small multiplicative order without a hypothesis
about large factors of p−1. No factorization is used by the input loader. -/
namespace BitRace.ShortOrder
open Finset EF.Criterion.LargeOrder

def maxDiv (p : ℕ) := (range p).sup fun m => m.divisors.card

theorem maxDiv_le {p : ℕ} (hp : p.Prime) : maxDiv p ^ 8 ≤ 2^(153+p.size) := by
  obtain ⟨m, mem, eq⟩ := exists_mem_eq_sup (range p) (nonempty_range_iff.mpr hp.ne_zero)
    (fun m => m.divisors.card)
  rw [maxDiv, eq, pow_add]
  exact (tau_eighth m).trans
    (Nat.mul_le_mul_left _ ((mem_range.mp mem).le.trans (Nat.lt_size_self p).le))

/-- Products within one order class are ordinary integers below p.
Every product has at most maxDiv p ordered representations. -/
theorem scaled_class {p d H : ℕ} (hp : p.Prime) (hd : 0 < d) (fit : H^2 ≤ p)
    (s : ZMod p) (hs : s ≠ 0) (A : Finset ℕ) (small : ∀ x ∈ A, 0 < x ∧ x < H)
    (root : ∀ x ∈ A, ((x : ZMod p) * s) ^ d = 1) :
    A.card ^ 2 ≤ maxDiv p * d := by
  let : Fact p.Prime := ⟨hp⟩
  let mul := fun z : ℕ × ℕ => z.1*z.2
  let T := (A ×ˢ A).image mul
  have valid (m) (hm : m ∈ T) : 0 < m ∧ m < p ∧ ((m : ZMod p)*s^2)^d = 1 := by
    obtain ⟨⟨x,y⟩, mem, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hy⟩ := mem_product.mp mem
    obtain ⟨xpos, xl⟩ := small _ hx
    obtain ⟨ypos, yl⟩ := small _ hy
    change 0 < x*y ∧ x*y < p ∧ (((x*y : ℕ) : ZMod p)*s^2)^d = 1
    refine ⟨Nat.mul_pos xpos ypos, ?_, ?_⟩
    · rw [sq] at fit
      exact (Nat.mul_lt_mul_of_pos_right xl ypos).trans_le
        ((Nat.mul_le_mul_left _ yl.le).trans fit)
    · rw [Nat.cast_mul, sq, mul_mul_mul_comm, mul_pow, root _ hx, root _ hy, one_mul]
  have card : T.card ≤ d := by
    let f : ↥T → ZMod p := fun x => x.val * s^2
    have inj : Function.Injective f := by
      intro i j e
      have ce : (i.val : ZMod p) = j.val := mul_right_cancel₀ (pow_ne_zero 2 hs) e
      have ev := congrArg ZMod.val ce
      rw [ZMod.val_natCast_of_lt (valid i i.property).2.1,
          ZMod.val_natCast_of_lt (valid j j.property).2.1] at ev
      exact Subtype.ext ev
    by_contra! lt
    have eq : (Polynomial.X ^ d : Polynomial (ZMod p)) = 1 := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
      · intro x
        simpa [f] using (valid x x.property).2.2
      · simp [lt]
    have deg := congrArg Polynomial.natDegree eq
    simp at deg
    omega
  rw [sq, ← card_product]
  apply le_trans _ (Nat.mul_le_mul_left (maxDiv p) card)
  apply card_le_mul_card_image (f := mul)
  intro m hm
  obtain ⟨pos,lt,_⟩ := valid _ hm
  apply le_trans _ (show m.divisors.card ≤ maxDiv p from Finset.le_sup (f := fun n =>
    n.divisors.card) (mem_range.mpr lt))
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨_,eq⟩ := mem_filter.mp h
    exact Nat.mem_divisors.mpr ⟨⟨y,eq.symm⟩,pos.ne'⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ eq
    change x = z at eq
    subst z
    obtain ⟨hxy,hx⟩ := mem_filter.mp h₁
    have hy := (mem_filter.mp h₂).2
    have hxpos := (small x (mem_product.mp hxy).1).1
    exact Prod.ext rfl (Nat.mul_left_cancel hxpos (hx.trans hy.symm))

theorem class_bound {p d H : ℕ} (hp : p.Prime) (hd : 0 < d) (fit : H^2 ≤ p)
    (A : Finset ℕ) (small : ∀ x ∈ A, 0 < x ∧ x < H)
    (root : ∀ x ∈ A, (x : ZMod p) ^ d = 1) :
    A.card ^ 2 ≤ maxDiv p * d := by
  have : Fact p.Prime := ⟨hp⟩
  apply scaled_class hp hd fit 1 one_ne_zero A small
  simpa only [mul_one] using root

/-- A nonpassing base has small order dividing p−1. -/
theorem miss_order {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (lt : x < p)
    (bad : ¬ Pass p x) :
    orderOf (x : ZMod p) ∈ (p-1).divisors ∧ orderOf (x : ZMod p) ≤ 2^(radius p.size) := by
  let : Fact p.Prime := ⟨hp⟩
  let unit := ZMod.unitOfCoprime x (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hx lt)).symm
  have cast : (unit : ZMod p) = (x : ZMod p) := ZMod.coe_unitOfCoprime _ _
  have val : (unit : ZMod p).val = x := by rw [cast, ZMod.val_natCast_of_lt lt]
  rw [← cast, orderOf_units]
  have div := orderOf_dvd_card (x := unit)
  rw [ZMod.card_units] at div
  refine ⟨Nat.mem_divisors.mpr ⟨div, by have := hp.two_le; omega⟩, ?_⟩
  by_contra! gt
  apply bad
  rw [← val]
  apply complete hp
  have h : p < (2^(radius p.size))^3 := by
    rw [← pow_mul]
    exact (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide)
      (by unfold radius; omega))
  exact h.trans_le (Nat.pow_le_pow_left gt.le 3)

/-- Any one common upper limit for orders dividing p-1. -/
theorem scaled_square {p H T : ℕ} (hp : p.Prime) (fit : H^2 ≤ p)
    (s : ZMod p) (hs : s ≠ 0) (A : Finset ℕ) (small : ∀ x ∈ A, 0 < x ∧ x < H)
    (info' : ∀ x ∈ A, orderOf ((x : ZMod p)*s) ∈ (p-1).divisors ∧
      orderOf ((x : ZMod p)*s) ≤ T) :
    A.card ^ 2 ≤ T * maxDiv p ^ 3 := by
  let f (a : ℕ) := orderOf ((a : ZMod p)*s)
  let B := (p-1).divisors
  let members (d : ℕ) := A.filter fun a => f a = d
  have info (x) (hx : x ∈ A) : f x ∈ B ∧ f x ≤ T := info' x hx
  have group (d : ℕ) (hd : d ∈ B) :
      (members d).card ^ 2 ≤ maxDiv p * T := by
    by_cases ne : (members d).Nonempty
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      have le := eq ▸ (info _ mem).2
      refine le_trans (scaled_class hp (Nat.pos_of_mem_divisors hd) fit s hs _
        (fun x h => small x (mem_filter.mp h).1) ?_) (Nat.mul_le_mul_left _ le)
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact pow_orderOf_eq_one _
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp
  have nz : p-1 ≠ 0 := by have := hp.two_le; omega
  have elem : 1 ∈ B := Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩
  obtain ⟨d,hd,eq⟩ := exists_mem_eq_sup B ⟨1,elem⟩ (fun j => (members j).card)
  have bound : A.card ≤ (members d).card * B.card := by
    apply card_le_mul_card_image_of_maps_to (f := f) (fun i hi => (info _ hi).1)
    intro j hj
    rw [← eq]
    exact Finset.le_sup (f := fun j => (members j).card) hj
  have few : B.card ≤ maxDiv p := Finset.le_sup (f := fun n => n.divisors.card)
    (mem_range.mpr (by have := hp.two_le; omega : p-1 < p))
  calc
    _ ≤ ((members d).card * B.card)^2 := Nat.pow_le_pow_left bound 2
    _ ≤ (maxDiv p * T) * (maxDiv p)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul (group d hd) (Nat.pow_le_pow_left few 2)
    _ = _ := by ring

theorem order_square {p H T : ℕ} (hp : p.Prime) (fit : H^2 ≤ p)
    (A : Finset ℕ) (small : ∀ x ∈ A, 0 < x ∧ x < H)
    (info' : ∀ x ∈ A, orderOf (x : ZMod p) ∈ (p-1).divisors ∧
      orderOf (x : ZMod p) ≤ T) :
    A.card ^ 2 ≤ T * maxDiv p ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  apply scaled_square hp fit 1 one_ne_zero A small
  simpa only [mul_one] using info'

/-- Uniform bound for all bad bases. This includes all order classes. -/
theorem miss_square {p H : ℕ} (hp : p.Prime) (fit : H^2 ≤ p)
    (A : Finset ℕ) (small : ∀ x ∈ A, 0 < x ∧ x < H) (bad : ∀ x ∈ A, ¬ Pass p x) :
    A.card ^ 2 ≤ 2^(radius p.size) * maxDiv p ^ 3 := by
  apply order_square hp fit A small
  intro x hx
  obtain ⟨pos,lt⟩ := small _ hx
  exact miss_order hp pos (by nlinarith) (bad x hx)

end BitRace.ShortOrder
