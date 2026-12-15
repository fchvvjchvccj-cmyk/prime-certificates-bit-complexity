import RaceTwistResidue

/-! 七个系数的立方整除式，允许任意正的互素余类。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist.Six
abbrev Vec := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
def val (c : Vec) (t : ℤ) := c.1+c.2.1*t+c.2.2.1*t^2+c.2.2.2.1*t^3+
  c.2.2.2.2.1*t^4+c.2.2.2.2.2.1*t^5+c.2.2.2.2.2.2*t^6

def height (c : Vec) (a b : ℤ) := |c.1|+a*|c.2.1|+a^2*|c.2.2.1|+
  a^3*(|c.2.2.2.1|+b*|c.2.2.2.2.1|+b^2*|c.2.2.2.2.2.1|+b^3*|c.2.2.2.2.2.2|)

def base (c : Vec) (m r : ℤ) := c.1*m^6-c.2.1*m^5*r+c.2.2.1*m^4*r^2-c.2.2.2.1*m^3*r^3+
  c.2.2.2.2.1*m^2*r^4-c.2.2.2.2.2.1*m*r^5+c.2.2.2.2.2.2*r^6

def slope (c : Vec) (m r : ℤ) := c.2.1*m^5-2*c.2.2.1*m^4*r+3*c.2.2.2.1*m^3*r^2-
  4*c.2.2.2.2.1*m^2*r^3+5*c.2.2.2.2.2.1*m*r^4-6*c.2.2.2.2.2.2*r^5

def bend (c : Vec) (m r : ℤ) := c.2.2.1*m^4-3*c.2.2.2.1*m^3*r+
  6*c.2.2.2.2.1*m^2*r^2-10*c.2.2.2.2.2.1*m*r^3+15*c.2.2.2.2.2.2*r^4

def fits (c : Vec) (m r n : ℤ) :=
  n^3 ∣ base c m r ∧ n^2 ∣ slope c m r ∧ n ∣ bend c m r

variable {c : Vec} {m r N a b t : ℤ}

theorem cube (h : fits c m r N) (co : IsCoprime r m) (hd : r+m*t ∣ N) :
    (r+m*t)^3 ∣ val c t := by
  apply ((shiftCo co t).pow (m:=3) (n:=6)).dvd_of_dvd_mul_left
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  obtain ⟨q,hq⟩ := hd
  subst N
  refine ⟨q^3*x+q^2*y+q*z+c.2.2.2.1*m^3+c.2.2.2.2.1*m^2*(m*t-3*r)+
    c.2.2.2.2.2.1*m*((m*t)^2-3*r*m*t+6*r^2)+
    c.2.2.2.2.2.2*((m*t)^3-3*r*(m*t)^2+6*r^2*m*t-10*r^3),?_⟩
  unfold base at hx
  unfold slope at hy
  unfold bend at hz
  unfold val
  linear_combination hx + (r+m*t)*hy + (r+m*t)^2*hz

theorem bound (c : Vec) (ha : 0<a) (lo : a≤t) (hi : t≤b) :
    a^3*|val c t|≤t^3*height c a b := by
  have ht : 0<t := by omega
  have e : |val c t| ≤ |c.1|+|c.2.1| *t+|c.2.2.1| *t^2+|c.2.2.2.1| *t^3+
      |c.2.2.2.2.1| *t^4+|c.2.2.2.2.2.1| *t^5+|c.2.2.2.2.2.2| *t^6 := by
    unfold val
    calc
      _ ≤ |c.1|+|c.2.1*t|+|c.2.2.1*t^2|+|c.2.2.2.1*t^3|+
          |c.2.2.2.2.1*t^4|+|c.2.2.2.2.2.1*t^5|+|c.2.2.2.2.2.2*t^6| := by
        repeat' first | exact le_rfl | apply le_trans (abs_add_le _ _) | apply add_le_add
      _ = _ := by simp [abs_mul,abs_pow,abs_of_pos ht]
  apply le_trans (mul_le_mul_of_nonneg_left e (by positivity))
  unfold height
  have i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le lo 3) (abs_nonneg c.1)
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le lo 2)
    (show 0≤a*t*|c.2.1| by positivity)
  have k := mul_le_mul_of_nonneg_right lo (show 0≤a^2*t^2*|c.2.2.1| by positivity)
  have l := mul_le_mul_of_nonneg_right hi (show 0≤a^3*t^3*|c.2.2.2.2.1| by positivity)
  have o := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hi 2)
    (show 0≤a^3*t^3*|c.2.2.2.2.2.1| by positivity)
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hi 3)
    (show 0≤a^3*t^3*|c.2.2.2.2.2.2| by positivity)
  linarith only [i,j,k,l,o,p]

theorem vanishes (h : fits c m r N) (co : IsCoprime r m) (hd : r+m*t ∣ N)
    (hr : 0<r) (hm : 0 < m) (ha : 0<a) (lo : a≤t) (hi : t≤b)
    (small : height c a b≤a^3*m^3) : val c t=0 := by
  have ht : 0<t := by omega
  have e := (bound c ha lo hi).trans (mul_le_mul_of_nonneg_left small (by positivity))
  have lt : |val c t| < (r+m*t)^3 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤a^3 by positivity)
    apply lt_of_le_of_lt e
    rw [show t^3*(a^3*m^3)=a^3*(m*t)^3 by ring]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)) (by positivity)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cube h co hd)
  rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : 0≤(r+m*t)^3)]
  exact lt
end BitRace.OrbitEnd.Joint.SumGate.Twist.Six
