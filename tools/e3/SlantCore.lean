import Mathlib

namespace BitRace.Slant

theorem divisors (P x y r s t : ℤ)
    (ht : t=x+(1+P*x)*y+(1+P*x)^2*r*s) :
    let E := 1+P*x
    let Z := x+E*y
    E^2 ∣ Z-t ∧ 1+P*Z=E*(1+P*y) := by
  dsimp only
  constructor
  · exact ⟨-r*s, by rw [ht]; ring⟩
  · ring

theorem localChart (P t U V C Y : ℚ) (hc : C=1+P*t)
    (hy : U*Y=1+P*C*V) :
    1+P*(t+C^2*V)=(C*U)*Y ∧ (C*U)*Y=C*(1+C*(P*V)) := by
  constructor
  · linear_combination -C*hy - hc
  · linear_combination C*hy

theorem swap (P t X C : ℚ) (hc : C=1+P*t) :
    t+X^2-X-t*(1+P*X)=X*(X-C) ∧
    1+P*X+P*(C-X)=1+P*C := by
  constructor
  · linear_combination X*hc
  · ring

theorem excess (H K q h η L : ℚ) (hk : K=H+7/5*η)
    (hη : 3*q/2-H ≤ 7/5*η) (hn : 0 ≤ η) (hh : 0 ≤ h)
    (hl : L ≤ 7/2*K+7/2*q-11/4*η-6*η-h/4) :
    L ≤ 25/4*H-5/8*q ∧ L ≤ 7/2*H+7/2*q ∧
    (H ≤ q → L ≤ 45/8*q) := by
  refine ⟨by linarith,by linarith,?_⟩
  intro he
  linarith

theorem pressure (H q p L : ℚ) (lo : L ≤ 25/4*H-5/8*q)
    (hi : L ≤ 7/2*H+7/2*q) :
    p/20+3*q/160 ≤ 13*H/4+p/20+49*q/80-5*L/8 := by linarith

theorem edge (u A D K q L : ℚ) (hu : 0 < u) :
    let z := 2*A/u
    let l := D/u
    (z-l/2)*K+2*A*q*(z-l)-u*q*(z^2-l^2)/2-L =
    (z-l/2)*(K-D*q)+2*A^2*q/u-L := by
  dsimp only
  field_simp
  ring

theorem sufficient (u w c : ℚ) (hu : 0 < u) :
    (c+max (2+u+w) ((1+w)/u) < 2*(1+u)^2/u) ↔
    0 < 2+(2-c)*u+u^2-u*w ∧ 0 < 1+(4-c)*u+2*u^2-w := by
  rw [← lt_sub_iff_add_lt', max_lt_iff]
  constructor
  · rintro ⟨h,g⟩
    field_simp at h g
    constructor <;> linarith
  · rintro ⟨h,g⟩
    constructor <;> field_simp <;> linarith

theorem mass (u v w c : ℚ) (he : c=4+2*u+v+w) :
    1+(4-c)*u+2*u^2-w=v+2*u^2-1+(6-c)*(1+u) := by
  linear_combination he

theorem small (u v B c : ℚ) (hu : u ≤ 1) (hv : v ≤ 1/2)
    (hb : B ≤ 7) (hc : c ≤ 6) :
    43/100 ≤ 28/5-u/10-3*v/10-12*B/25-13*c/50 := by linarith

theorem endpoint (u : ℚ) (hl : 3/10 ≤ u) (hu : u ≤ 11/20) :
    129/400 ≤ 2-47*u/10+3*u^2 ∧ 1/5 ≤ -1/10+2*u/5+2*u^2 := by
  constructor
  · nlinarith [sq_nonneg (u-11/20)]
  · nlinarith [sq_nonneg (u-3/10)]

theorem unary : (0:ℚ) < 2*60*288-(6-1/4+1/1000)*60*61-
    1/4*(287-60)*(287-60+1) := by norm_num

-- 对最高横行抽出局部线性因子后，剩余次数不能超过剩余高度所允许的值。
theorem top (f B h a k l : ℚ) (hf : 2 ≤ f) (hb : 2*f ≤ B)
    (ha : a ≤ k) (hl : (f-1)*l ≤ h) (hr : (k-a)*B ≤ h+l) (hn : 0 ≤ l) :
    k*f ≤ h+a*f := by
  have r : 2*f*(k-a) ≤ h+l := by nlinarith
  nlinarith

end BitRace.Slant
