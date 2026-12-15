import RaceSieve

/-! 除去真实阶商后再取余。负侧差不为零的条件不能省略。 -/
namespace BitRace.Sieve
variable {A C f x y R g : ℕ}

theorem signedLower (px : 0<x) (py : 0<y) (af : 1≤A*f)
    (rel : C/f+x=A*f*(x*y)+y)
    (lo : R≤x-y ∨ R≤y-x) :
    (A*f-1)*R+A*f≤C/f := by
  have h : R+2≤x+y := by omega
  have t : R+1≤x*y := by nlinarith
  have w : x≤x*y := by nlinarith
  have u := Nat.mul_le_mul_left (A*f-1) t
  have v : A*f-1+1=A*f := by omega
  nlinarith only [u,rel,w,py,v,congrArg (fun z : ℕ => z*(x*y)) v]

theorem positiveLower (px : 0<x) (py : 0<y)
    (rel : C/f=A*f*(x*y)+x+y) (lo : R≤x+y) :
    (A*f+1)*R≤C/f+A*f := by
  have t : R≤x*y+1 := by nlinarith
  nlinarith only [rel,lo,Nat.mul_le_mul_left (A*f) t]

theorem common (pf : 0<f) (fc : f ∣ C) (ga : g ∣ A) (gc : g ∣ C) :
    g / Nat.gcd g f ∣ Nat.gcd A (C/f) := by
  apply Nat.dvd_gcd ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g f)).trans ga)
  apply (Interval.strip g f _ pf).mp
  rwa [Nat.mul_div_cancel' fc]

theorem quart (ph : 1<A) (pf : 0<f) (h : f^2*(A+1)≤A^2+1+f) :
    f^2≤A := by
  by_contra! large
  have t : A+1≤f^2 := by omega
  have b : f≤A := by
    by_contra! no
    have u := Nat.mul_le_mul_right (A+1) (show (A+1)^2≤f^2 by gcongr;omega)
    nlinarith [show f^2*A≥f by nlinarith]
  nlinarith [Nat.mul_le_mul_right (A+1) t]

#print axioms signedLower
#print axioms positiveLower
#print axioms common
#print axioms quart
end BitRace.Sieve
