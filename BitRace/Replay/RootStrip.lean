import BitRace.Replay.RootList

/-! Remove the common integer content before looking for modular
roots. No assumption about the content being a unit modulo q. -/
namespace BitRace.DigitClass.Lifting.Poly3
variable {f : Poly3} {x : ℤ}

def divisor (f : Poly3) :=
  Nat.gcd (Nat.gcd f.a.natAbs f.b.natAbs) (Nat.gcd f.c.natAbs f.d.natAbs)

def strip (f : Poly3) : Poly3 :=
  let g : ℤ := f.divisor
  ⟨f.a/g,f.b/g,f.c/g,f.d/g⟩

theorem content (f : Poly3) :
    (f.divisor:ℤ)*f.strip.a = f.a ∧ (f.divisor:ℤ)*f.strip.b = f.b ∧
    (f.divisor:ℤ)*f.strip.c = f.c ∧ (f.divisor:ℤ)*f.strip.d = f.d := by
  have l : f.divisor ∣ Nat.gcd f.a.natAbs f.b.natAbs := Nat.gcd_dvd_left _ _
  have r : f.divisor ∣ Nat.gcd f.c.natAbs f.d.natAbs := Nat.gcd_dvd_right _ _
  exact ⟨Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (l.trans (Nat.gcd_dvd_left _ _))),
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (l.trans (Nat.gcd_dvd_right _ _))),
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (r.trans (Nat.gcd_dvd_left _ _))),
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (r.trans (Nat.gcd_dvd_right _ _)))⟩

theorem intact (reg : Regular f) : (f.divisor:ℤ) ≠ 0 ∧ Regular f.strip := by
  obtain ⟨h,j,_⟩ := f.content
  rcases reg with a|b
  · have t : (f.divisor:ℤ)*f.strip.a ≠ 0 := h.symm ▸ a
    exact ⟨(mul_ne_zero_iff.mp t).1,Or.inl (mul_ne_zero_iff.mp t).2⟩
  · have t : (f.divisor:ℤ)*f.strip.b ≠ 0 := j.symm ▸ b
    exact ⟨(mul_ne_zero_iff.mp t).1,Or.inr (mul_ne_zero_iff.mp t).2⟩

theorem same (reg : Regular f) (x : ℤ) : f.strip.atX x = 0 ↔ f.atX x = 0 := by
  obtain ⟨a,b,c,d⟩ := f.content
  have h : (f.divisor:ℤ)*f.strip.atX x = f.atX x := by
    unfold atX
    linear_combination x^3*a + x^2*b + x*c + d
  rw [← h,mul_eq_zero,or_iff_right (intact reg).1]

end BitRace.DigitClass.Lifting.Poly3
