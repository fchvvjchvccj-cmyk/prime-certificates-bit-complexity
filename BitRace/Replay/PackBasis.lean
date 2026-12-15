import BitRace.Replay.PackCore

/-! The convolution identities hold over Z/nZ even in the
presence of zero divisors. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset Polynomial
variable {n h : ℕ} [NeZero h]

noncomputable def pol (x : ZMod h → ZMod n) : (ZMod n)[X] :=
  ∑ i, C (x i) * X^i.val

theorem of_slot (x : ZMod h → ZMod n) (j : ZMod h) :
    (pol x).coeff j.val = x j := by
  rw [pol,finsetSum_coeff,sum_eq_single j]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right (fun e => ne (ZMod.val_injective _ e.symm))]
  · simp

theorem short_pol (x : ZMod h → ZMod n) : (pol x).natDegree < h := by
  have pos := NeZero.pos h
  refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := ZMod.val_lt i;omega)

theorem readback (f : (ZMod n)[X]) (low : f.natDegree < h) :
    pol (fun i : ZMod h => f.coeff i.val)=f := by
  ext k
  rcases lt_or_ge k h with small|large
  · have e := of_slot (fun i : ZMod h => f.coeff i.val) (k:ZMod h)
    rwa [ZMod.val_natCast_of_lt small] at e
  · rw [coeff_eq_zero_of_natDegree_lt ((short_pol _).trans_le large),
      coeff_eq_zero_of_natDegree_lt (low.trans_le large)]

theorem wrap_mul {R : Type} [CommRing R] {X : R} (one : X^h=1) (i j : ZMod h) :
    X^(i+j).val = X^i.val * X^j.val := by
  rw [← pow_add,ZMod.val_add]
  calc
    _ = X^((i.val+j.val)%h+h*((i.val+j.val)/h)) := by
      rw [pow_add,pow_mul,one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem modulo {R : Type} [CommRing R] (φ : (ZMod n)[X] →+* R) (one : φ X^h=1)
    (x y : ZMod h → ZMod n) :
    φ (pol x)*φ (pol y) = φ (pol (cyc x y)) := by
  simp only [pol,cyc,_root_.map_sum,_root_.map_mul,_root_.map_pow,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.addLeft i)
  intro j
  rw [show Equiv.addLeft i j=i+j from rfl,add_sub_cancel_left,wrap_mul one]
  ring

theorem quotient (x y : ZMod h → ZMod n) :
    X^h-1 ∣ pol x*pol y - pol (cyc x y) := by
  let I : Ideal (ZMod n)[X] := Ideal.span {X^h-1}
  let φ := Ideal.Quotient.mk I
  have one : φ X^h=1 := by
    rw [← _root_.map_pow,← sub_eq_zero,← _root_.map_one φ,← _root_.map_sub]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  change φ _ = 0
  rw [_root_.map_sub,_root_.map_mul,modulo φ one,sub_self]

end BitRace.PowerClass.Shift.Packed
