import LucasTwoGate

/-! 生成阶段。相邻迹直接恢复二次代数的两坐标。 -/
namespace LucasTwoGenerate
open BitRace.Hidden
variable {K : Type} [Field K] {u v d : K}

theorem parameter (a : K) (nz : 1-3*a^2≠0) :
    ((1+6*a+3*a^2)/(1-3*a^2))^2-3*((1+2*a+3*a^2)/(1-3*a^2))^2= -2 := by
  rw [div_pow,div_pow,←mul_div_assoc,←sub_div,div_eq_iff (pow_ne_zero 2 nz)]
  ring

theorem ladder {x y : K} (unit : x*y=1) (i : ℕ) :
    let X := D (x+y) i
    let Y := D (x+y) (i+1)
    D (x+y) (2*i)=X^2-2 ∧ D (x+y) (2*i+1)=X*Y-(x+y) ∧
    D (x+y) (2*i+2)=Y^2-2 := by
  have e : x^i*y^i=1 := by rw [←mul_pow,unit,one_pow]
  have f : x^(i+1)*y^(i+1)=1 := by rw [←mul_pow,unit,one_pow]
  dsimp only
  simp only [traceD unit]
  constructor
  · rw [two_mul,pow_add,pow_add];linear_combination -2*e
  constructor
  · rw [two_mul,pow_succ,pow_succ,pow_succ,pow_succ,pow_add,pow_add]
    linear_combination -(x+y)*e
  rw [show 2*i+2=i+1+(i+1) by omega,pow_add x (i+1),pow_add y (i+1)]
  linear_combination -2*f

theorem recover (two : (2:K)≠0) (sq : d^2=3) (nm : u^2-3*v^2= -2) (j : ℕ) :
    let a := u+v*d
    let b := u-v*d
    let z := a/b
    let w := b/a
    let X := D (-2*u^2-2) j
    let Y := D (-2*u^2-2) (j+1)
    let A := a*z^j
    let B := b*w^j
    A*B= -2 ∧ A/B=z^(2*j+1) ∧ -(Y+X)=u*(A+B) ∧ -(Y-X)=v*d*(A-B) := by
  let a := u+v*d
  let b := u-v*d
  let z := a/b
  let w := b/a
  obtain ⟨ab,inv,tr⟩ := LucasNormTwo.trace two sq nm
  change a*b= -2 at ab
  change z*w=1 at inv
  change z+w= -2*u^2-2 at tr
  have nz := mul_ne_zero_iff.mp (ab ▸ neg_ne_zero.mpr two : a*b≠0)
  have zz : z= -(a^2)/2 := by
    unfold z;rw [div_eq_div_iff nz.2 two];linear_combination a*ab
  have ww : w= -(b^2)/2 := by
    unfold w;rw [div_eq_div_iff nz.1 two];linear_combination b*ab
  dsimp only
  rw [←tr,traceD inv,traceD inv,pow_succ z j,pow_succ w j]
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_mul_mul_comm,←mul_pow,inv,one_pow,mul_one];exact ab
  · rw [mul_div_mul_comm,←div_pow,show z/w=z^2 by unfold z w;rw [div_div_eq_mul_div];ring,
      ←pow_mul,pow_succ z (2*j),mul_comm]
  · change -(z^j*z+w^j*w+ (z^j+w^j))=u*(a*z^j+b*w^j)
    rw [zz,ww]
    generalize (-(a^2)/2)^j=h
    generalize (-(b^2)/2)^j=l
    unfold a b at *
    field_simp
    linear_combination -(h+l)*ab
  · change -(z^j*z+w^j*w- (z^j+w^j))=v*d*(a*z^j-b*w^j)
    rw [zz,ww]
    generalize (-(a^2)/2)^j=h
    generalize (-(b^2)/2)^j=l
    unfold a b at *
    field_simp
    linear_combination (h+l)*ab
end LucasTwoGenerate
