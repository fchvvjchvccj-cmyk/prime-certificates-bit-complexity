import BitRace.Replay.NormShared

/-! 将共享的四次同余在二次代数中求范数。线性项系数为单位时恢复第三个根。 -/
namespace BitRace.NormOrbit.Third

section
variable {R : Type} [CommSemiring R]

def evenPart (x : R) := 9*x^4+2011*x^2+12803
def oddPart (x : R) := 2*x*(18*x^2+679)

end

section
variable {R : Type} [CommRing R]

theorem expand (x r : R) (h : r^2=37) :
    joint (-7) 3 (x+r) = evenPart x + oddPart x*r := by
  unfold joint evenPart oddPart
  linear_combination (9*r^2+36*x*r+54*x^2+346)*h

theorem extract {x : R} (unit : IsUnit (oddPart x)) (eq : evenPart x ^ 2=37*oddPart x ^ 2) :
    ∃ r : R, r^2=37 ∧ joint (-7) 3 (x+r)=0 := by
  let r := -evenPart x*↑unit.unit⁻¹
  have h : r^2=37 := by
    rw [show r= -evenPart x*↑unit.unit⁻¹ by rfl,mul_pow,neg_sq,eq,
      mul_assoc,←mul_pow,unit.mul_val_inv];ring
  refine ⟨r,h,?_⟩
  rw [expand _ _ h]
  unfold r
  rw [mul_left_comm,unit.mul_val_inv,mul_one,add_neg_cancel]

theorem triple {x : R} (cp : IsUnit (12:R)) (unit : IsUnit (oddPart x))
    (eq : evenPart x ^ 2=37*oddPart x ^ 2) :
    IsSquare (-7:R) ∧ IsSquare (-19:R) ∧ IsSquare (37:R) := by
  obtain ⟨r,h,t⟩ := extract unit eq
  have u : IsUnit ((-7:R)- -19) := by rwa [show (-7:R)- -19=12 by ring]
  obtain ⟨a,b⟩ := (joint_iff (c:=3) (by ring) u).mpr ⟨_,t⟩
  exact ⟨a,b,r,by rw [←sq,h]⟩

end

variable {n x : ℕ}

theorem orbits [NeZero n] (odd : Odd n) (cp : Nat.Coprime 12 n)
    (unit : (oddPart x).Coprime n) (eq : n ∣ evenPart x ^ 2 - 37*oddPart x ^ 2)
    (pos : 37*oddPart x ^ 2 ≤ evenPart x ^ 2)
    (u : IsPrimitiveRoot (n:ZMod 7) 3) (v : IsPrimitiveRoot (n:ZMod 19) 9)
    (w : IsPrimitiveRoot (n:ZMod 37) 18) :
    Twin.Orbit n 7 ∧ Twin.Orbit n 19 ∧ Twin.Orbit n 37 := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr unit
  have hc := (ZMod.isUnit_iff_coprime _ _).mpr cp
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr eq
  rw [Nat.cast_sub pos,sub_eq_zero] at z
  unfold evenPart oddPart at z hu
  push_cast at z hu hc
  obtain ⟨a,b,c⟩ := triple (x:=(x:ZMod n)) hc hu z
  refine ⟨Twin.bySquare (by decide) (by decide) odd (Twin.coprime _ (by decide) u) u ?_,
    Twin.bySquare (by decide) (by decide) odd (Twin.coprime _ (by decide) v) v ?_,
    Twin.bySquare (by decide) (by decide) odd (Twin.coprime _ (by decide) w) w ?_⟩
  · rwa [show disc 7= -7 by decide,Int.cast_neg,Int.cast_ofNat]
  · rwa [show disc 19= -19 by decide,Int.cast_neg,Int.cast_ofNat]
  · rwa [show disc 37=37 by decide,Int.cast_ofNat]

end BitRace.NormOrbit.Third
