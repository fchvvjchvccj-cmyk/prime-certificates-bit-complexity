import RaceRadixParts
import RaceTwistThreshold

/-! 固定因子方向的六次式。除 x² 后两侧费用分别按 y 和 x 估计。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix.Band
open Twist.Six
variable {n x y F U V r : ℕ}

def poly (z : Vec) (n r : ℤ) := z.1*n^2+z.2.1*n*r+z.2.2.1*r^2+z.2.2.2.1*r^3+
  z.2.2.2.2.1*r^4+z.2.2.2.2.2.1*r^5+z.2.2.2.2.2.2*r^6
def j1 (z : Vec) (n r : ℤ) := z.2.1*n+2*z.2.2.1*r+3*z.2.2.2.1*r^2+
  4*z.2.2.2.2.1*r^3+5*z.2.2.2.2.2.1*r^4+6*z.2.2.2.2.2.2*r^5
def j2 (z : Vec) (r : ℤ) := z.2.2.1+3*z.2.2.2.1*r+
  6*z.2.2.2.2.1*r^2+10*z.2.2.2.2.2.1*r^3+15*z.2.2.2.2.2.2*r^4
def j3 (z : Vec) (r : ℤ) := z.2.2.2.1+4*z.2.2.2.2.1*r+
  10*z.2.2.2.2.2.1*r^2+20*z.2.2.2.2.2.2*r^3
def j4 (z : Vec) (r : ℤ) := z.2.2.2.2.1+5*z.2.2.2.2.2.1*r+15*z.2.2.2.2.2.2*r^2
def j5 (z : Vec) (r : ℤ) := z.2.2.2.2.2.1+6*z.2.2.2.2.2.2*r

def valid (z : Vec) (n F r : ℤ) :=
  F^6 ∣ poly z n r ∧ F^5 ∣ j1 z n r ∧ F^4 ∣ j2 z r ∧
  F^3 ∣ j3 z r ∧ F^2 ∣ j4 z r ∧ F ∣ j5 z r

def weight (z : Vec) (U V : ℤ) := |z.1| *V^2+|z.2.1| *V+|z.2.2.1|+|z.2.2.2.1| *U+
  |z.2.2.2.2.1| *U^2+|z.2.2.2.2.2.1| *U^3+|z.2.2.2.2.2.2| *U^4

theorem shift {z : Vec} {n F r x : ℤ} (h : valid z n F r) (d : F ∣ x-r) :
    F^6 ∣ poly z n x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d',hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ := h
  obtain ⟨k,hk⟩ := d
  rw [show x=r+F*k by omega]
  refine ⟨a+b*k+c*k^2+d'*k^3+e*k^4+f*k^5+z.2.2.2.2.2.2*k^6,?_⟩
  unfold poly at *
  unfold j1 at hb
  unfold j2 at hc
  unfold j3 at hd
  unfold j4 at he
  unfold j5 at hf
  linear_combination ha+F*k*hb+(F*k)^2*hc+(F*k)^3*hd+(F*k)^4*he+(F*k)^5*hf

theorem vanish {z : Vec} (h : valid z n F r) (modulo : x ≡ r [MOD F])
    (cp : n.Coprime F) (prod : n=x*y) (xu : x≤U) (yv : y≤V)
    (small : weight z U V < (F:ℤ)^6) : poly z n x=0 := by
  have dv := shift h modulo.symm.dvd
  let w : ℤ := z.1*(y:ℤ)^2+z.2.1*y+z.2.2.1+z.2.2.2.1*x+
    z.2.2.2.2.1*(x:ℤ)^2+z.2.2.2.2.2.1*(x:ℤ)^3+z.2.2.2.2.2.2*(x:ℤ)^4
  have e : poly z n x=(x:ℤ)^2*w := by unfold poly w;rw [prod,Nat.cast_mul];ring
  rw [e] at dv ⊢
  have cc : IsCoprime (F:ℤ) (x:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using cp.symm.of_dvd_right (show x ∣ n from ⟨y,prod⟩))
  have dvd := (cc.pow (m:=6) (n:=2)).dvd_of_dvd_mul_left dv
  have size : |w|≤weight z U V := by
    have xi : (x:ℤ)≤U := by exact_mod_cast xu
    have yi : (y:ℤ)≤V := by exact_mod_cast yv
    unfold w weight
    calc
      _ ≤ |z.1*(y:ℤ)^2|+|z.2.1*y|+|z.2.2.1|+|z.2.2.2.1*x|+
          |z.2.2.2.2.1*(x:ℤ)^2|+|z.2.2.2.2.2.1*(x:ℤ)^3|+|z.2.2.2.2.2.2*(x:ℤ)^4| := by
            repeat' first | exact le_rfl | apply le_trans (abs_add_le _ _) | apply add_le_add
      _ ≤ _ := by simp only [abs_mul,abs_pow,Int.abs_natCast];gcongr
  have zero : w=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
    rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : 0≤(F:ℤ)^6)]
    exact size.trans_lt small
  rw [zero,mul_zero]

end BitRace.OrbitEnd.Joint.SumGate.Radix.Band
