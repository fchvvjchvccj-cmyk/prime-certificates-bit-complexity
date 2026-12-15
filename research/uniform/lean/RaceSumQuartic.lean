import RaceSumRecover

/-! 只验两个齐次同余，不向验证器提供约数、模逆或格约化过程。
    低次项用区间左端、高次项用右端，均相对于 u² 控制。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

namespace Quartic
abbrev Vec := ℤ × ℤ × ℤ × ℤ × ℤ

def val (c : Vec) (t : ℤ) := c.1+c.2.1*t+c.2.2.1*t^2+c.2.2.2.1*t^3+c.2.2.2.2*t^4

def base (c : Vec) (m : ℤ) :=
  c.1*m^4-c.2.1*m^3+c.2.2.1*m^2-c.2.2.2.1*m+c.2.2.2.2

def slope (c : Vec) (m : ℤ) :=
  c.2.1*m^3-2*c.2.2.1*m^2+3*c.2.2.2.1*m-4*c.2.2.2.2

def fits (c : Vec) (m n : ℤ) := n^2 ∣ base c m ∧ n ∣ slope c m

def height (c : Vec) (a b : ℤ) :=
  |c.1|+a*|c.2.1|+a^2*(|c.2.2.1|+b*|c.2.2.2.1|+b^2*|c.2.2.2.2|)

variable {c : Vec} {m a b t N d : ℤ}

theorem square (h : fits c m N) (hd : 1+m*t ∣ N) : (1+m*t)^2 ∣ val c t := by
  have co : IsCoprime (1+m*t) m := ⟨1,-t,by ring⟩
  apply (co.pow (m:=2) (n:=4)).dvd_of_dvd_mul_left
  have e : m^4*val c t = base c m + (1+m*t)*slope c m+
      (1+m*t)^2*(c.2.2.1*m^2+c.2.2.2.1*m*(m*t-2)+c.2.2.2.2*((m*t)^2-2*m*t+3)) := by
    unfold val base slope;ring
  rw [e]
  exact dvd_add (dvd_add ((pow_dvd_pow_of_dvd hd 2).trans h.1)
    (by rw [sq];exact mul_dvd_mul (dvd_refl _) (hd.trans h.2))) (dvd_mul_right _ _)

theorem heightBound (c : Vec) (ha : 0<a) (lo : a≤t) (hi : t≤b) :
    a^2*|val c t|≤t^2*height c a b := by
  have ht : 0<t := by omega
  have e : |val c t| ≤ |c.1|+|c.2.1| *t+|c.2.2.1| *t^2+|c.2.2.2.1| *t^3+|c.2.2.2.2| *t^4 := by
    unfold val
    calc
      _ ≤ |c.1|+|c.2.1*t|+|c.2.2.1*t^2|+|c.2.2.2.1*t^3|+|c.2.2.2.2*t^4| := by
        repeat' first | exact le_rfl | apply le_trans (abs_add_le _ _) | apply add_le_add
      _ = _ := by simp [abs_mul,abs_pow,abs_of_pos ht]
  apply le_trans (mul_le_mul_of_nonneg_left e (sq_nonneg a))
  unfold height
  have i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le lo 2) (abs_nonneg c.1)
  have j := mul_le_mul_of_nonneg_right lo (show 0≤a*t*|c.2.1| by positivity)
  have k := mul_le_mul_of_nonneg_right hi (show 0≤a^2*t^2*|c.2.2.2.1| by positivity)
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hi 2)
    (show 0≤a^2*t^2*|c.2.2.2.2| by positivity)
  linarith only [i,j,k,l]

theorem vanishes (h : fits c m N) (hd : 1+m*t ∣ N) (hm : 0 < m) (ha : 0<a)
    (lo : a≤t) (hi : t≤b) (small : height c a b≤a^2*m^2) : val c t=0 := by
  have ht : 0<t := by omega
  have e := (heightBound c ha lo hi).trans (mul_le_mul_of_nonneg_left small (sq_nonneg t))
  have lt : |val c t| < (1+m*t)^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤a^2 by positivity)
    apply lt_of_le_of_lt e
    rw [show t^2*(a^2*m^2)=a^2*(m*t)^2 by ring]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)) (by positivity)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (square h hd)
  rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (sq_nonneg (1+m*t))]
  exact lt
end Quartic
end BitRace.OrbitEnd.Joint.SumGate
