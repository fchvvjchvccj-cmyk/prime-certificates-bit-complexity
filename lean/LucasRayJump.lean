import LucasRayEnd

/-! 迹的返回值即使在非约化环也能跳步。保留一次差分，避免误把重根当周期。 -/
namespace LucasRayJump
open BitRace.Hidden LucasBlend LucasDelta LucasBraid
variable {R : Type} [CommRing R] {x : R} {m : ℕ}

theorem stride (t : R) (n k : ℕ) :
    D t (n+2*k)+D t n=D t k*D t (n+k) := by
  let P := Polynomial ℤ
  let F := FractionRing P
  let E := AlgebraicClosure F
  let g := (algebraMap F E).comp (algebraMap P F)
  have inj : Function.Injective g := (algebraMap F E).injective.comp (IsFractionRing.injective P F)
  let X : P := Polynomial.X
  have eq : D X (n+2*k)+D X n=D X k*D X (n+k) := by
    apply inj
    rw [map_add,map_mul,mapD,mapD,mapD,mapD]
    obtain ⟨a,b,h,e⟩ := LucasBraid.roots (by norm_num : (2:E)≠0) (g X)
    have v : a^k*b^k=1 := by rw [←mul_pow,h,one_pow]
    rw [e,LucasBlend.eval h,LucasBlend.eval h,LucasBlend.eval h,LucasBlend.eval h]
    simp only [pow_add,mul_comm 2 k,pow_mul]
    linear_combination -(a^n+b^n)*v
  have w := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) t) eq
  rw [map_add,map_mul,mapD,mapD,mapD,mapD] at w
  simpa [X,Polynomial.eval₂RingHom] using w

theorem jump (h : D x m=2) (q r : ℕ) :
    D x (r+q*m)=D x r+q*(D x (r+m)-D x r) := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q a b =>
    have e := stride x (r+q*m) m
    rw [h,show r+q*m+2*m=r+(q+2)*m by ring,
      show r+q*m+m=r+(q+1)*m by ring,a,b] at e
    push_cast at e ⊢
    linear_combination e

theorem miss : D (7:ZMod 125) 5=2 ∧ D (7:ZMod 125) 6≠D (7:ZMod 125) 1 := by
  decide +kernel

theorem projectiveHeight (a b c d : ℤ) :
    4*(a^2-a*b+b^2)*(c^2-c*d+d^2)=
    (2*a*c-a*d-b*c+2*b*d)^2+3*(a*d-b*c)^2 := by ring

theorem ramified (a b : ℤ) :
    9 ∣ a^2-a*b+b^2 → 3 ∣ a ∧ 3 ∣ b := by
  intro dvd
  have h : (a:ZMod 9)^2-a*b+(b:ZMod 9)^2=0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2-a*b+b^2) 9).mpr dvd
  have table : ∀ x y : ZMod 9, x^2-x*y+y^2=0 → 3*x=0 ∧ 3*y=0 := by decide +kernel
  obtain ⟨u,v⟩ := table _ _ h
  have f : 9 ∣ 3*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact u)
  have g : 9 ∣ 3*b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact v)
  omega

end LucasRayJump
