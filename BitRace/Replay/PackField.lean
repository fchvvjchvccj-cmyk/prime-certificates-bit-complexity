import BitRace.Replay.PackBasis

/-! Cyclic coefficient test equivalent to the original shift
condition, without assuming that the input is prime. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset Polynomial
variable {h n a : ℕ} [NeZero h] [Nontrivial (ZMod n)]

theorem zero_iff (x : ZMod h → ZMod n) : X^h-1 ∣ pol x ↔ ∀ i, x i=0 := by
  constructor
  · intro yes i
    have eq : pol x = 0 := by
      by_contra nz
      have mon : ((X:(ZMod n)[X])^h-1).Monic := by
        simpa using monic_X_pow_sub_C (1:ZMod n) (NeZero.ne h)
      have deg := mon.natDegree_le_of_dvd nz yes
      have high : ((X:(ZMod n)[X])^h-1).natDegree=h := by
        simpa using natDegree_X_pow_sub_C (n:=h) (1:ZMod n)
      rw [high] at deg
      exact (short_pol x).not_ge deg
    rw [← of_slot x i,eq,coeff_zero]
  · intro all
    simp [pol,all]

theorem check (x y : ZMod h → ZMod n) :
    X^h-1 ∣ pol x*pol y ↔ ∀ i, cyc x y i=0 := by
  rw [← zero_iff]
  have q := quotient x y
  exact ⟨fun yes => (dvd_sub_right yes).mp q,fun yes => (dvd_sub_left yes).mp q⟩

omit [Nontrivial (ZMod n)] in
theorem spread (f : (ZMod n)[X]) (lo : f.natDegree < h) (a : ℕ) :
    perm h a f = ∑ i : ZMod h, C (f.coeff i.val)*X^((a:ZMod h)*i).val := by
  have big : perm h a f = ∑ i ∈ range h, C (f.coeff i)*X^(a*i%h) := by
    apply sum_subset (range_mono (show f.natDegree+1 ≤ h by omega))
    intro i _ notin
    rw [mem_range] at notin
    rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_mul]
  rw [big]
  apply sum_bij (fun (i : ℕ) _ => (i:ZMod h))
  · intro i _
    exact mem_univ _
  · intro i hi j hj eq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro i _
    exact ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩
  · intro i hi
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi),← Nat.cast_mul,ZMod.val_natCast]

omit [Nontrivial (ZMod n)] in
theorem permutes (x : ZMod h → ZMod n) (unit : a.Coprime h) :
    perm h a (pol x) = pol (fun i => x ((↑(ZMod.unitOfCoprime a unit)⁻¹:ZMod h)*i)) := by
  rw [spread _ (short_pol x)]
  conv_rhs => rw [pol]
  let u := ZMod.unitOfCoprime a unit
  let e : ZMod h ≃ ZMod h :=
    { toFun := fun i => ↑u * i
      invFun := fun i => ↑u⁻¹ * i
      left_inv := fun i => by dsimp only;rw [← mul_assoc,Units.inv_mul,one_mul]
      right_inv := fun i => by dsimp only;rw [← mul_assoc,Units.mul_inv,one_mul] }
  apply Fintype.sum_equiv e
  intro i
  change C ((pol x).coeff i.val) * X^((a:ZMod h)*i).val = C (x ((↑u⁻¹:ZMod h)*e i))*X^(e i).val
  rw [of_slot,show e i=↑u*i from rfl,← mul_assoc (↑u⁻¹:ZMod h),Units.inv_mul,one_mul,
    show (u:ZMod h)=(a:ZMod h) from ZMod.coe_unitOfCoprime a unit]

end BitRace.PowerClass.Shift.Packed
