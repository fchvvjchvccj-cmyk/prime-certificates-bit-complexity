import BitRace.Replay.PeriodField

/-! When the powers of n already exhaust all units, no polynomial
evidence is needed for that leaf. -/
namespace BitRace.PowerClass
open Finset
variable {n h p : ℕ}

theorem universal (ph : 1 < h) (cop : n.Coprime h) (full : period n h = h.totient)
    (div : p ∣ n) : Orbit n h p := by
  let : NeZero h := ⟨by omega⟩
  let g := ZMod.unitOfCoprime n cop
  let a := ZMod.unitOfCoprime p (cop.of_dvd_left div)
  let S := (range (period n h)).image (fun i : ℕ => g^i)
  have size : S.card = period n h := by
    unfold S
    rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    have l : i < orderOf g := (mem_range.mp hi).trans_eq (unit_period cop)
    have r : j < orderOf g := (mem_range.mp hj).trans_eq (unit_period cop)
    exact pow_injOn_Iio_orderOf (x := g) l r eq
  have all : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    rw [card_univ,size,full,ZMod.card_units_eq_totient]
  have hit : a ∈ S := by rw [all];exact mem_univ _
  obtain ⟨i,hi,eq⟩ := mem_image.mp hit
  have e := congrArg (fun t : (ZMod h)ˣ => (t : ZMod h)) eq.symm
  simp only [g,a,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow] at e
  exact ⟨i,mem_range.mp hi,(ZMod.natCast_eq_natCast_iff _ _ _).mp e⟩

end BitRace.PowerClass


/-! Joint power classes. A small cross test can align exponents
from two larger moduli. Coprime periods need no such test. -/
namespace BitRace.PowerClass
variable {n h k p x y d u v : ℕ}

theorem periodic (ph : 0 < h) (cop : n.Coprime h) :
    n^x ≡ n^y [MOD h] ↔ x ≡ y [MOD period n h] := by
  have ofFinite : IsOfFinOrder (n:ZMod h) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_,live ph cop,pow_orderOf_eq_one _⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
  exact ofFinite.pow_eq_pow_iff_modEq

theorem returns (ph : 0 < h) (cop : n.Coprime h) :
    period n h ∣ x ↔ n^x ≡ 1 [MOD h] := by
  simpa only [pow_zero,Nat.modEq_zero_iff_dvd] using
    (periodic (x := x) (y := 0) ph cop).symm

theorem merge_period (ph : 0 < h) (pk : 0 < k) (left : n.Coprime h)
    (right : n.Coprime k) : period n (Nat.lcm h k) = Nat.lcm (period n h) (period n k) := by
  have both : n.Coprime (Nat.lcm h k) := (left.mul_right right).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have e (x : ℕ) : period n (Nat.lcm h k) ∣ x ↔ Nat.lcm (period n h) (period n k) ∣ x := by
    rw [returns (Nat.lcm_pos ph pk) both,← Nat.modEq_and_modEq_iff_modEq_lcm,
      ← returns ph left,← returns pk right]
    exact ⟨fun a => Nat.lcm_dvd a.1 a.2,fun b => ⟨(Nat.dvd_lcm_left _ _).trans b,
      (Nat.dvd_lcm_right _ _).trans b⟩⟩
  exact Nat.dvd_antisymm ((e _).mpr (dvd_refl _)) ((e _).mp (dvd_refl _))

theorem link (pu : 0 < u) (pv : 0 < v) (a : u ∣ h) (b : v ∣ k)
    (left : n.Coprime h) (right : n.Coprime k) (lx : p ≡ n^x [MOD h])
    (ry : p ≡ n^y [MOD k]) (joint : Orbit n (Nat.lcm u v) p) :
    x ≡ y [MOD Nat.gcd (period n u) (period n v)] := by
  obtain ⟨i,_,hit⟩ := joint
  have eq := (Nat.modEq_and_modEq_iff_modEq_lcm.mpr hit)
  have fi := (periodic pu (left.of_dvd_right a)).mp ((lx.of_dvd a).symm.trans eq.1)
  have ij := (periodic pv (right.of_dvd_right b)).mp (eq.2.symm.trans (ry.of_dvd b))
  exact (fi.of_dvd (Nat.gcd_dvd_left _ _)).trans (ij.of_dvd (Nat.gcd_dvd_right _ _))

theorem assemble (ph : 0 < h) (pk : 0 < k) (left : n.Coprime h) (right : n.Coprime k)
    (lx : p ≡ n^x [MOD h]) (ry : p ≡ n^y [MOD k])
    (agree : x ≡ y [MOD Nat.gcd (period n h) (period n k)]) :
    Orbit n (Nat.lcm h k) p := by
  let z := Nat.chineseRemainder' agree
  have m : z.val < period n (Nat.lcm h k) := by
    rw [merge_period ph pk left right]
    exact Nat.chineseRemainder'_lt_lcm agree (live ph left).ne' (live pk right).ne'
  refine ⟨z.val,m,Nat.modEq_and_modEq_iff_modEq_lcm.mp ?_⟩
  exact ⟨lx.trans ((periodic ph left).mpr z.property.1.symm),
    ry.trans ((periodic pk right).mpr z.property.2.symm)⟩

end BitRace.PowerClass
