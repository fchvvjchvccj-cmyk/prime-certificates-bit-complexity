import CubicExclusion

/-! 只用一个标量积和非恒定坐标的射影验证。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {K : Type*} [Field K] {x y z : K} {A B M n p : ℕ}

theorem ratioStep (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (e : x^(A+B)*z^B=y^(A+B)*x^B) :
    (x/y)^A=(y/z)^B := by
  rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ hy) (pow_ne_zero _ hz)]
  apply mul_right_cancel₀ (pow_ne_zero B hx)
  simp only [pow_add] at e
  convert e using 1 <;> ring

theorem ratioPower {v : K} (hv : v ≠ 0) (hne : x≠y)
    (f : x^(A+B)*z^B=v) (g : y^(A+B)*x^B=v) (h : z^(A+B)*y^B=v)
    (e : M=A^2+A*B+B^2) (cp : B.Coprime M) (rel : A ≡ B*n [MOD M])
    (j : ℕ) (fr : (j=0 ∧ (x/y)^p=x/y) ∨ (j=1 ∧ (x/y)^p=y/z) ∨ (j=2 ∧ (x/y)^p=z/x)) :
    1<orderOf (x/y) ∧ orderOf (x/y) ∣ M ∧
    p ≡ n^j [MOD orderOf (x/y)] ∧ (x/y)^n=y/z := by
  have ab : A+B≠0 := by
    intro bad
    rw [show A=0 by omega,show B=0 by omega] at e
    rw [show B=0 by omega,e] at cp
    simp at cp
  have nz (a b : K) (t : a^(A+B)*b^B=v) : a≠0 := by
    rintro rfl
    rw [zero_pow ab,zero_mul] at t
    exact hv t.symm
  have hx := nz _ _ f
  have hy := nz _ _ g
  have hz := nz _ _ h
  apply localPower _ (ratioStep hx hy hz (f.trans g.symm))
    (ratioStep hy hz hx (g.trans h.symm)) (ratioStep hz hx hy (h.trans f.symm))
    e cp rel _ j fr
  · field_simp
  · exact fun eq => hne ((div_eq_one_iff_eq hy).mp eq)

theorem firstSquare {d : ℕ} (hd : d ∣ 1519) (hne : ¬ d ∣ 2*459-1) : 31 ≤ d := by
  by_contra! low
  interval_cases d <;> revert hne hd <;> decide

end BitRace.CubicGate.Actual.Parts
