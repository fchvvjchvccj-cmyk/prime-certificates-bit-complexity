import LucasOneGap
/-! 在迹的层面恢复七部和符号。每个几何分量各自检查。 -/
namespace LucasSigned
open LucasSurface
variable {K : Type} [Field K] {x y : K}

theorem same (hx : x ≠ 0) (hy : y ≠ 0) (h : tr x = tr y) :
    x = y ∨ x = y⁻¹ := by
  unfold tr at h
  have w : (x-y)*(x-y⁻¹)=0 := by
    field_simp at h ⊢
    linear_combination h
  exact (mul_eq_zero.mp w).imp sub_eq_zero.mp sub_eq_zero.mp

theorem flippedRoot (hx : x ≠ 0) (hy : y ≠ 0) (f : tr x = -(tr y)) (g : y^7=1) :
    x^7 = -1 := by
  have e : tr x = tr (-y) := by rw [f];simp only [tr,inv_neg];ring
  rcases same hx (neg_ne_zero.mpr hy) e with r|r
  · rw [r,show (-y)^7= -(y^7) by ring,g]
  · rw [r,inv_pow,show (-y)^7= -(y^7) by ring,g];simp

theorem recover (hx : x ≠ 0) (hy : y ≠ 0) (f : (tr x)^2 = (tr y)^2) :
    x^2=y^2 ∨ x^2=(y^2)⁻¹ := by
  apply same (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  unfold tr at f ⊢
  rw [←show (x+x⁻¹)^2-2=x^2+(x^2)⁻¹ by field_simp;ring,f]
  field_simp;ring

theorem rotate {a b c : K} (two : (2:K)≠0)
    (f : a^2=1) (g : b^2=1) (h : c^2=1) (tot : a+b+c= -1)
    (q : ℕ) (fr : a^q=a ∧ b^q=b) :
    ¬(a^q=b ∧ b^q=c) ∧ ¬(a^q=c ∧ b^q=a) := by
  rw [fr.1,fr.2]
  have v := (signCycle two f g h tot).2
  exact ⟨v,fun t => v ⟨t.2.symm,t.2.trans t.1⟩⟩

theorem both {u w : K} {d s k : ℕ} (two : (2:K)≠0)
    (hw : IsPrimitiveRoot w 7) (a : u^(7^k)=w^(5^k))
    (f : y^(2^s)= -1) (top : u^d=1) (bot : y^d=1) :
    2^(s+1)*7^(k+1) ∣ d :=
  LucasOneGap.joinOrders (LucasPi.localOrder k hw a) (flipped two _ s f) top bot

theorem signCost (p b h : ℕ) (e : 7*b ≤ 6*(p+1)) (d : h+b=p) :
    p ≤ 7*h+6 := by omega

theorem jointCount (p b q r good : ℝ)
    (g : 4*good = 6*(p+1-b)-2*(q-r))
    (t : ℝ) (a : |7*b-(p+1)| ≤ 24*t)
    (c : |2*q-3*(p+1)| ≤ 6*t) (e : |14*r-3*(p+1)| ≤ 150*t) :
    |14*good-9*(p+1)| ≤ 168*t := by
  rw [abs_le] at a c e ⊢
  constructor <;> linarith

end LucasSigned
