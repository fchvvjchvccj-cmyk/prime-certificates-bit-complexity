import BitRace.ShiftRace

/-! Use representatives near the opposite side of a cyclic
quotient. No translate hits the same short interval twice. -/
namespace BitRace.PowerClass.Shift.Short
open Finset
variable {G : Type} [CommGroup G] [Finite G]

def Hits (D : Finset G) := ∀ x : G, x ≠ 1 → ∃ i < orderOf x, x^i ∈ D

def jump (m q : ℕ) := (m/q)*(q/2)

theorem jump_size {m q : ℕ} (pr : q.Prime) (dv : q ∣ m) :
    m ≤ 3*jump m q ∧ 2*jump m q ≤ m := by
  have := pr.two_le
  have low := Nat.mul_le_mul_left (m/q) (by omega : q ≤ 3*(q/2))
  have high := Nat.mul_le_mul_left (m/q) (by omega : 2*(q/2) ≤ q)
  rw [Nat.div_mul_cancel dv] at low high
  unfold jump
  constructor <;> nlinarith

theorem jump_order {g : G} {q : ℕ} (pr : q.Prime) (dv : q ∣ orderOf g) :
    orderOf (g^jump (orderOf g) q) = q := by
  have o := orderOf_pow_orderOf_div (orderOf_pos g).ne' dv
  have cp : (orderOf (g^(orderOf g/q))).Coprime (q/2) := by
    rw [o,pr.coprime_iff_not_dvd]
    have := pr.two_le
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [jump,pow_mul,cp.orderOf_pow,o]

def Apart (D T : Finset G) := ∀ a ∈ D, ∀ x : G, x ∈ T ∨ a*x ∈ T

theorem gap {g : G} {m l : ℕ} (gen : orderOf g=m) (le : l ≤ m)
    (D : Finset G)
    (where' : ∀ a ∈ D, ∃ j : ℕ, l ≤ j ∧ j+l ≤ m ∧ a=g^j) :
    ∃ T : Finset G, T.card+l = Nat.card G ∧ Apart D T := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let J := (range l).image (g^·)
  have card : J.card=l := by
    unfold J
    rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    exact pow_injOn_Iio_orderOf (x:=g) ((mem_range.mp hi).trans_le (le.trans_eq gen.symm))
      ((mem_range.mp hj).trans_le (le.trans_eq gen.symm)) eq
  refine ⟨Jᶜ,by rw [← card,card_compl_add_card,Nat.card_eq_fintype_card],?_⟩
  intro a ha x
  by_contra! bad
  have left : x ∈ J := of_not_not (fun e => bad.1 (mem_compl.mpr e))
  have right : a*x ∈ J := of_not_not (fun e => bad.2 (mem_compl.mpr e))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp left
  obtain ⟨k,hk,eq⟩ := mem_image.mp right
  obtain ⟨j,lo,up,rfl⟩ := where' a ha
  have l1 := mem_range.mp hi
  have l2 := mem_range.mp hk
  rw [← pow_add] at eq
  have : k=j+i := pow_injOn_Iio_orderOf (x:=g) (show k < orderOf g by omega)
    (show j+i < orderOf g by omega) eq
  omega

end BitRace.PowerClass.Shift.Short
