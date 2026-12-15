import tools.e3.ProbeGate
namespace BitRace.Probe
open Signed Finset

theorem rootTwo (n T k : ℕ) (hit : D (T:ZMod n) (k*2)=0) :
    D (T:ZMod n) k ^ 2=2 := by
  rw [← compose,D,D,D] at hit
  linear_combination hit

theorem split {n : ℕ} [NeZero n] {x y : ZMod n}
    (sx : x^2=2) (sy : y^2=2) (diff : x≠y) (opp : x≠ -y) :
    1<(x-y).val.gcd n ∧ (x-y).val.gcd n<n := by
  have nonzero : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have z : (x-y)*(x+y)=0 := by linear_combination sx-sy
  have ne : (x-y).val.gcd n≠1 := by
    intro eq
    have u : IsUnit (x-y) := by
      simpa using (ZMod.isUnit_iff_coprime (x-y).val n).mpr eq
    have a := u.mul_left_cancel (show (x-y)*(x+y)=(x-y)*0 by rw [z,mul_zero])
    exact opp (eq_neg_of_add_eq_zero_left a)
  have le := Nat.gcd_le_right (x-y).val nonzero
  have dv := Nat.gcd_dvd_left (x-y).val n
  have nz := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right (x-y).val n) nonzero
  have h : (x-y).val.gcd n≠n := by
    intro eq
    rw [eq] at dv
    have a := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    rw [ZMod.natCast_zmod_val] at a
    exact diff (sub_eq_zero.mp a)
  omega

theorem localFactor {n q : ℕ} [NeZero n] (dv : q ∣ n) (t h : ℕ)
    (hit : D (t:ZMod q) h=0) : q ∣ (D (t:ZMod n) h).val.gcd n := by
  refine Nat.dvd_gcd ?_ dv
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← map_natCast (ZMod.castHom dv (ZMod q)),ZMod.natCast_zmod_val,
    traceMap,map_natCast,hit]

theorem sumBits (a : ℕ) :
    (∑ i ∈ range (a+1), i)*2=a*(a+1) := by
  rw [sum_range_id_mul_two,Nat.add_sub_cancel,mul_comm]

def gain (a s c H m : ℚ) := s*a-(c+H/m)*a*(a+1)/(2*(2*a+1))

theorem volume (a s c u v : ℚ) (pos : 0<a) :
    (s*a*(2*a+1)-(c*a*(a+1)/2-u*a*(a+1)/2+v*a*(a+1)/2))/(2*a+1) =
    gain a s c (v-u) 1 := by
  unfold gain
  field_simp
  ring

theorem five : gain 2 1 (305/100) (54/100) 3=31/500 ∧
    128*gain 2 1 (305/100) (54/100) 3 > 2+1+4/4+3/2 := by norm_num [gain]

theorem thirteen : gain 6 2 (71/10) (156/100) 6=36/325 ∧
    128*gain 6 2 (71/10) (156/100) 6 > 6+1+12/4+4/2 := by norm_num [gain]

/-- 已知真因子的带号根在每一行保留指定幂次。 -/
theorem row {q x z Y : ℤ} (dy : q ∣ Y) (dx : q ∣ x-z) (a i : ℕ) :
    q^a ∣ Y^(a-i)*(x-z)^i := by
  have d := mul_dvd_mul (pow_dvd_pow_of_dvd dy (a-i)) (pow_dvd_pow_of_dvd dx i)
  rw [← pow_add] at d
  exact dvd_trans (pow_dvd_pow q (by omega : a≤a-i+i)) d

end BitRace.Probe
