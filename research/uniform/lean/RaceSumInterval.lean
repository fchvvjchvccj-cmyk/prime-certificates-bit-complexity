import RaceSumProof

/-! 四次式的区间非零证书。把闭区间参数写成两个非负距离的比。
    端项严格同号，其余三项不反号即可，区间外的根不影响结论。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

namespace Quartic
def edge (c : Vec) (l r : ℤ) :=
  4*c.1+(3*l+r)*c.2.1+(2*l^2+2*l*r)*c.2.2.1+
  (l^3+3*l^2*r)*c.2.2.2.1+4*l^3*r*c.2.2.2.2
def middle (c : Vec) (l r : ℤ) :=
  6*c.1+3*(l+r)*c.2.1+(l^2+4*l*r+r^2)*c.2.2.1+
  3*l*r*(l+r)*c.2.2.2.1+6*l^2*r^2*c.2.2.2.2

set_option maxHeartbeats 900000 in
theorem identity (c : Vec) (l r t : ℤ) :
    (r-l)^4*val c t=val c l*(r-t)^4+edge c l r*(r-t)^3*(t-l)+
    middle c l r*(r-t)^2*(t-l)^2+edge c r l*(r-t)*(t-l)^3+val c r*(t-l)^4 := by
  unfold val edge middle;ring

theorem excludes {c : Vec} {l r : ℤ} (h : 0<val c l*val c r ∧
    0≤val c l*edge c l r ∧ 0≤val c l*middle c l r ∧ 0≤val c l*edge c r l)
    {u : ℕ} (hl : l≤(u:ℤ)) (hr : (u:ℤ)≤r) : val c u≠0 := by
  rintro he
  obtain ⟨a,b,d,e⟩ := h
  have hp : 0<val c l*val c l := mul_self_pos.mpr (left_ne_zero_of_mul a.ne')
  rcases hl.eq_or_lt with eq|lt
  · rw [eq,he] at hp;omega
  have x : 0<(u:ℤ)-l := by omega
  have y : 0≤r-(u:ℤ) := by omega
  have g := congrArg (val c l * ·) (identity c l r u)
  rw [he,mul_zero,mul_zero] at g
  have b₁ := mul_nonneg b (show 0≤(r-u)^3*((u:ℤ)-l) by positivity)
  have b₂ := mul_nonneg d (show 0≤(r-u)^2*((u:ℤ)-l)^2 by positivity)
  have b₃ := mul_nonneg e (show 0≤(r-u)*((u:ℤ)-l)^3 by positivity)
  linarith only [g,b₁,b₂,b₃,mul_pos a (pow_pos x 4),mul_nonneg hp.le (pow_nonneg y 4)]
end Quartic
end BitRace.OrbitEnd.Joint.SumGate
