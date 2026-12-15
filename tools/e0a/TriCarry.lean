import TriTrace

/-! 两个方向的有限进位法。小端不必逐项枚举。 -/
namespace BitRace.Tri

theorem gap {H v : ℤ} (h : 0<H) (e : -H<v*H) (f : v*H<H) : v=0 := by
  by_contra bad
  rcases show v≤-1 ∨ 1≤v by omega with z|z <;> nlinarith

set_option maxHeartbeats 2400000 in
theorem carry {H L R c a b k : ℤ} (big : 10000≤H)
    (lo : 1≤c) (hi : c≤9) (odd : c%2=1)
    (l1 : 100*|L-2*H|≤H) (r1 : 100*|R|≤H)
    (ap : 2≤a) (bp : 2≤b) (ea : a%2=0) (eb : b%2=0)
    (ek : k%4=2) (prod : a*b=L-k)
    (eq : b-c*a=R+k*H ∨ b-c*a= -(R+k*H)) : False := by
  have l2 := abs_le.mp (show |100*(L-2*H)|≤H by rw [abs_mul];norm_num;exact l1)
  have r2 := abs_le.mp (show |100*R|≤H by rw [abs_mul];norm_num;exact r1)
  have ua : c*a≤9*a := by nlinarith
  have va : a≤c*a := by nlinarith
  have cap : a*b≤3*H := by
    by_contra! bad
    have z := mul_le_mul_of_nonneg_right bad.le (show 0≤H-10 by omega)
    rcases eq with e|e <;> nlinarith [congrArg (· * H) prod]
  have ka : -28≤k ∧ k≤28 := by
    constructor <;> by_contra! bad <;> rcases eq with e|e <;> nlinarith
  have small : a≤3 ∨ b≤27 := by
    by_contra! bad
    have s : b<H := by nlinarith [bad.1]
    have t : 9*a<H := by nlinarith [bad.2]
    rcases show k≤-2 ∨ 2≤k by omega with h|h <;> rcases eq with e|e <;> nlinarith
  have mult (x : ℤ) (even : x%2=0) : x*k%4=0 := by
    have ex : x=2*(x/2) := by omega
    have ey : k=2*(k/2) := by omega
    rw [show x*k=4*((x/2)*(k/2)) by
      linear_combination k*ex+2*(x/2)*ey]; simp
  rcases small with ac|bc
  · have e := mult a ea
    have ax : -3*H≤100*a*R ∧ 100*a*R≤3*H := by
      have d : -3*H≤100*a*R := by nlinarith [r2.1]
      exact ⟨by omega,by nlinarith [r2.2]⟩
    have ca : c*a^2≤81 := by nlinarith
    rcases eq with z|z
    · have t : 2-a*k=0 := by
        apply gap (H:=H) (by omega) <;> nlinarith [congrArg (a * ·) z,ka.1,ka.2,ax.1,ax.2]
      omega
    · have t : 2+a*k=0 := by
        apply gap (H:=H) (by omega) <;> nlinarith [congrArg (a * ·) z,ka.1,ka.2,ax.1,ax.2]
      omega
  · have e := mult b eb
    have d : -27*H≤100*b*R := by nlinarith [r2.1]
    have f : 100*b*R≤27*H := by nlinarith [r2.2]
    have g : -9*H≤100*c*(L-2*H) := by nlinarith [l2.1]
    have h : 100*c*(L-2*H)≤9*H := by nlinarith [l2.2]
    have i : -252≤c*k := by nlinarith [ka.1]
    have j : c*k≤252 := by nlinarith [ka.2]
    rcases eq with z|z
    · have t : 2*c+b*k=0 := by
        apply gap (H:=H) (by omega) <;> nlinarith [congrArg (b * ·) z,congrArg (c * ·) prod]
      omega
    · have t : 2*c-b*k=0 := by
        apply gap (H:=H) (by omega) <;> nlinarith [congrArg (b * ·) z,congrArg (c * ·) prod]
      omega

end BitRace.Tri
