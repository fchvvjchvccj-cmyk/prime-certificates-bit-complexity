import TriPrime

/-! 二元二次型的换根。只要求两个坐标不能同时含非平凡公因子。 -/
namespace BitRace.Star

def form (k x y : ℤ) := x^2+k*x*y-y^2

theorem turn (k x y : ℤ) : form k (-y) x = -form k x y := by
  unfold form
  ring

theorem jump (k x y : ℤ) : form k (y-k*x) x = -form k x y := by
  unfold form
  ring

theorem extreme {K X Y Z : ℤ} (large : 10≤K) (low : 1≤X)
    (a : X≤Y) (b : X≤Z) (plus : K*X≤Y+Z) (prod : Y*Z≤X^2+K+1)
    (par : X=1 → 2≤Y ∧ 2≤Z) : False := by
  have u : (K-2)*X^2≤K+1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left plus (show 0≤X by omega)]
  have one : X=1 := by
    by_contra z
    have d : 2≤X := by omega
    nlinarith [mul_le_mul_of_nonneg_left (show 4≤X^2 by nlinarith) (show 0≤K-2 by omega)]
  obtain ⟨i,j⟩ := par one
  subst X
  nlinarith [mul_nonneg (show 0≤Y-2 by omega) (show 0≤Z-2 by omega)]

theorem smaller {k x y : ℤ} (large : 10 ≤ |k|) (ev : k%2=0)
    (eq : |form k x y| = |1-k|) (low : 0 < |x|) (le : |x| ≤ |y|) :
    |y-k*x| < |x| := by
  by_contra! b
  apply extreme large (by omega : 1 ≤ |x|) le b
  · rw [←abs_mul]
    simpa only [sub_sub_cancel] using abs_sub y (y-k*x)
  · rw [←abs_mul,sq_abs,show y*(y-k*x)=x^2-form k x y by unfold form;ring]
    have e := abs_sub (x^2) (form k x y)
    rw [abs_of_nonneg (sq_nonneg x),eq] at e
    have t := abs_sub (1:ℤ) k
    rw [abs_one] at t
    omega
  · intro one
    have k2 : k=2*(k/2) := by omega
    have ex : k*x=2*((k/2)*x) := by rw [←mul_assoc,←k2]
    have u : x^2=1 := by nlinarith [sq_abs x]
    have odd : (form k x y)%2=1 := by
      simp only [abs_eq_max_neg] at eq
      omega
    unfold form at odd
    rw [u,ex,mul_assoc,Int.sub_emod,Int.add_emod 1,Int.mul_emod 2] at odd
    have yy : y%2=0 := by
      rw [sq,Int.mul_emod y] at odd
      by_contra z
      rw [show y%2=1 by omega] at odd
      norm_num at odd
    simp only [abs_eq_max_neg] at le b one ⊢
    omega

theorem descend {k x y : ℤ} (large : 10 ≤ |k|) (ev : k%2=0)
    (eq : |form k x y| = |1-k|) (low : 0 < |x|) (le : |x| ≤ |y|)
    (cop : IsCoprime x y) : False := by
  have lt := smaller large ev eq low le
  have next : IsCoprime (y-k*x) x := by
    obtain ⟨u,v,h⟩ := cop
    exact ⟨v,u+k*v,by linear_combination h⟩
  have val : |form k (y-k*x) x| = |1-k| := by rw [jump,abs_neg,eq]
  by_cases z : y-k*x=0
  · rw [z] at next val
    obtain ⟨u,v,h⟩ := next
    have e : |v| * |x| = 1 := by rw [←abs_mul,show v*x=1 by simpa using h,abs_one]
    have d : 1 ≤ |v| := by
      by_contra! b
      have := abs_nonneg v
      rw [show |v| = 0 by omega,zero_mul] at e
      omega
    have one : |x| = 1 := by nlinarith
    have u1 : x^2=1 := by nlinarith [sq_abs x]
    unfold form at val
    rw [u1] at val
    norm_num at val
    simp only [abs_eq_max_neg] at val large
    omega
  exact descend large ev val (abs_pos.mpr z) lt.le next
termination_by x.natAbs
decreasing_by simpa only [←Int.ofNat_lt,Int.natCast_natAbs] using lt

end BitRace.Star
