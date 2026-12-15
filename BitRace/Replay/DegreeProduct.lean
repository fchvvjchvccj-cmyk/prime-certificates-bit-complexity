import BitRace.Replay.DegreeBase

/-! Exact products with no wraparound. For a prime auxiliary h,
the target is the constant vector of ones. No primality assumption
on the coefficient modulus is needed. -/
namespace BitRace.PowerClass.Degree
open Shift.Packed Polynomial Finset
variable {n h : ℕ} [NeZero h] [Nontrivial (ZMod n)]

theorem exact_product (x y : ZMod h → ZMod n)
    (low : (pol x).natDegree+(pol y).natDegree < h) :
    pol x*pol y=pol (cyc x y) := by
  have mon : ((X:(ZMod n)[X])^h-1).Monic := by
    simpa using monic_X_pow_sub_C (1:ZMod n) (NeZero.ne h)
  have size : ((X:(ZMod n)[X])^h-1).natDegree=h := by
    simpa using natDegree_X_pow_sub_C (n:=h) (1:ZMod n)
  apply sub_eq_zero.mp
  by_contra ne
  have high := mon.natDegree_le_of_dvd ne (quotient x y)
  rw [size] at high
  exact high.not_gt ((natDegree_sub_le _ _).trans_lt
    (max_lt ((natDegree_mul_le).trans_lt low) (short_pol _)))

omit [Nontrivial (ZMod n)] in
theorem ones [Fact h.Prime] :
    pol (fun _ : ZMod h => (1:ZMod n))=cyclotomic h (ZMod n) := by
  rw [cyclotomic_prime,pol]
  simp only [map_one,one_mul]
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ZMod h))
  · intro i _
    exact mem_univ _
  · intro i hi j hj eq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro i _
    exact ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩
  · intro i hi
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]

omit [Nontrivial (ZMod n)] in
theorem read_cyc (x y : ZMod h → ℕ) (j : ZMod h) :
    cyc (fun i => (x i:ZMod n)) (fun i => (y i:ZMod n)) j =
      ((cyc x y j:ℕ):ZMod n) := by simp [cyc]

theorem equal [Fact h.Prime] (x y : ZMod h → ℕ)
    (lo : (pol (fun i => (x i:ZMod n))).natDegree+
          (pol (fun i => (y i:ZMod n))).natDegree < h) :
    pol (fun i => (x i:ZMod n)) * pol (fun i => (y i:ZMod n)) = cyclotomic h (ZMod n) ↔
      ∀ j, cyc x y j ≡ 1 [MOD n] := by
  rw [exact_product _ _ lo,← ones]
  constructor
  · intro eq j
    have ev := congrArg (fun f : (ZMod n)[X] => f.coeff j.val) eq
    rw [of_slot,of_slot,read_cyc] at ev
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  · intro all
    congr 1
    funext j
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (all j)
    rw [Nat.cast_one] at eq
    exact (read_cyc x y j).trans eq

end BitRace.PowerClass.Degree
