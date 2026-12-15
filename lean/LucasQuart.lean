import LucasRadix
/-! 四次族的变号下降，保留退到零之前的全部递推信息。 -/
namespace LucasQuart
def form (k x y : ℤ) := x^2+k*x*y-y^2
def seq (k : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i+2 => k*seq k (i+1)+seq k i

theorem shrink {k x y : ℤ} (big : 3≤ |k|) (ev : k%2=0 → 8≤ |k|)
    (eq : |form k x y|= |1-k|) (lo : 0< |x|) (le : |x|≤ |y|) :
    |y-k*x|< |x| := by
  by_contra! z
  have s : |k| *  |x|≤ |y|+ |y-k*x| := by
    rw [←abs_mul];simpa only [sub_sub_cancel] using abs_sub y (y-k*x)
  have p : |y| *  |y-k*x|≤ |x|^2+ |k|+1 := by
    rw [←abs_mul,sq_abs,show y*(y-k*x)=x^2-form k x y by unfold form;ring]
    have e := abs_sub (x^2) (form k x y)
    rw [abs_of_nonneg (sq_nonneg x),eq] at e
    have t := abs_sub (1:ℤ) k
    rw [abs_one] at t
    omega
  have i : (|k|-2)* |x|^2≤ |k|+1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr z),
      mul_le_mul_of_nonneg_left s lo.le]
  have bound : |x|≤2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show 9≤ |x|^2 by nlinarith) (show 0≤ |k|-2 by omega)]
  simp only [abs_eq_max_neg] at eq
  unfold form at eq
  by_cases a : |x|=1
  · have e : k%2=0 ∧ y%2=0 := by
      have m : x=1 ∨ x= -1 := by simp only [abs_eq_max_neg] at *;omega
      have g : (1+k*y-y*y)%2=(1-k)%2 := by
        rcases m with rfl|rfl <;> ring_nf at eq ⊢ <;> omega
      rw [Int.sub_emod,Int.add_emod,Int.mul_emod k,Int.mul_emod y,Int.sub_emod 1 k] at g
      have kt : k%2=0 ∨ k%2=1 := by omega
      have yt : y%2=0 ∨ y%2=1 := by omega
      rcases kt with h|h <;> rcases yt with f|f <;> norm_num [h,f] at g
      omega
    have q := ev e.1
    have m : x=1 ∨ x= -1 := by simp only [abs_eq_max_neg] at *;omega
    have y2 : 2≤ |y| := by simp only [abs_eq_max_neg] at *;omega
    have z2 : 2≤ |y-k*x| := by rcases m with rfl|rfl <;> simp only [mul_one,mul_neg,abs_eq_max_neg] at * <;> omega
    rw [a] at s p
    nlinarith [mul_nonneg (sub_nonneg.mpr y2) (sub_nonneg.mpr z2)]
  have u : |x|=2 := by omega
  rw [u] at i
  have w : |k|=3 := by nlinarith
  have q : k=3 ∨ k= -3 := by simp only [abs_eq_max_neg] at *;omega
  have m : x=2 ∨ x= -2 := by simp only [abs_eq_max_neg] at *;omega
  rw [u,w] at p
  have y8 : |y|≤8 := by nlinarith
  have g : -8≤y ∧ y≤8 := by simp only [abs_eq_max_neg] at *;omega
  obtain ⟨g1,g2⟩ := g
  rcases m with rfl|rfl <;> rcases q with rfl|rfl <;> interval_cases y <;> norm_num at *

theorem down {k x y : ℤ} (big : 3≤ |k|) (ev : k%2=0 → 8≤ |k|)
    (eq : |form k x y|= |1-k|) (le : |x|≤ |y|) :
    ∃ d : ℤ, ∃ i : ℕ, d^2= |1-k| ∧ x=d*seq k i ∧ y=d*seq k (i+1) := by
  by_cases a : x=0
  · subst x
    simp [form] at eq
    exact ⟨y,0,by simpa [sq_abs] using eq,by simp [seq],by simp [seq]⟩
  have lt := shrink big ev eq (abs_pos.mpr a) le
  have e : |form k (y-k*x) x|= |1-k| := by
    rw [show form k (y-k*x) x= -form k x y by unfold form;ring,abs_neg,eq]
  obtain ⟨d,i,r,u,v⟩ := down big ev e lt.le
  exact ⟨d,i+1,r,v,by rw [seq];linear_combination u+k*v⟩
termination_by x.natAbs
decreasing_by simpa only [←Int.ofNat_lt,Int.natCast_natAbs] using lt

end LucasQuart
