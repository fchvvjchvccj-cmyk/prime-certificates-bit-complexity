import LucasDeltaWindow
/-! 稀疏二次族的符号商。全程使用整数，不丢失负商。 -/
namespace LucasSparse
variable {d P a b x t : ℤ}

theorem flat (hd : 0<d) (eq : a*b=3*d^2) (sub : b-a=197*d) : False := by
  have h : (a+b)^2=38821*d^2 := by
    linear_combination 4*eq+(b-a+197*d)*sub
  obtain ⟨u,hu⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show d^2 ∣ (a+b)^2 by rw [h];exact dvd_mul_left ..)
  rw [hu,mul_pow,mul_comm (38821:ℤ)] at h
  have e := mul_left_cancel₀ (by positivity : d^2≠0) h
  rcases le_or_gt |u| 197 with h|h
  · nlinarith [sq_abs u,abs_nonneg u]
  · have : 198≤|u| := by omega
    nlinarith [sq_abs u]

theorem cap (hd : 0<d) (hp : 198≤P) (hx : 1≤|x|) (ht : 1≤|t|)
    (eq : x^2+d*(4*P*t-197)*x=3*d^2+t)
    (sg : |x| * |t|=x*t) :
    P* |t| * |x|≤d := by
  have e : d* |x| *197 ≤ d* |x| *((P-1)* |t|) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have f : |t| ≤ d* |x| * |t| := le_mul_of_one_le_left (by positivity) (by nlinarith)
  have g : d*197*x≤d*197* |x| := mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0<3*d)
  nlinarith only [e,f,g,eq,le_abs_self t,sq_nonneg x,congrArg (fun z : ℤ => 4*d*P*z) sg]

theorem witness (hd : 0<d) (hp : 198≤P) (ha : 1≤a) (hb : 1≤b)
    (eq : (3*d^2)*(4*P*d)+197*d=(4*P*d)*(a*b)+b-a) :
    ∃ x t : ℤ, 1≤|x| ∧ 1≤|t| ∧ P* |t| * |x|≤d ∧
      x^2+d*(4*P*t-197)*x=3*d^2+t := by
  let t := a*b-3*d^2
  have sub : a-b=d*(4*P*t-197) := by unfold t;linear_combination eq
  have ht : 1≤|t| := by
    by_contra! z
    have e : t=0 := abs_eq_zero.mp (by have := abs_nonneg t;omega)
    rw [e] at sub
    exact flat hd (sub_eq_zero.mp e : a*b=3*d^2) (by linarith)
  have ub := hb.trans (le_abs_self b)
  have ua : 1≤|-a| := by rw [abs_neg];exact ha.trans (le_abs_self a)
  rcases le_or_gt 0 t with h|h
  · have ex : b^2+d*(4*P*t-197)*b=3*d^2+t := by rw [←sub];unfold t;ring
    exact ⟨b,t,ub,ht,cap hd hp ub ht ex (by
      rw [abs_of_nonneg (by omega : 0≤b),abs_of_nonneg h]),ex⟩
  · have ex : (-a)^2+d*(4*P*t-197)*(-a)=3*d^2+t := by rw [←sub];unfold t;ring
    exact ⟨-a,t,ua,ht,cap hd hp ua ht ex (by
      rw [abs_neg,abs_of_nonneg (by omega : 0≤a),abs_of_neg h];ring),ex⟩

theorem core (eq : x^2+d*(4*P*t-197)*x=3*d^2+t) :
    let u := 3*d-(4*P*t-197)*x
    x^2=t+d*u ∧ u^2 ≡ t*(4*P*t-197)^2 [ZMOD d] := by
  dsimp only
  constructor
  · linear_combination eq
  rw [Int.modEq_iff_dvd]
  refine ⟨(4*P*t-197)^2*((4*P*t-197)*x-3*d)+6*(4*P*t-197)*x-9*d,?_⟩
  linear_combination -(4*P*t-197)^2*eq
end LucasSparse
