import LucasObstruction

/-! 射影直线交数的二阶矩和二进制 Eisenstein 数字。 -/
namespace LucasDigit
variable {ι : Type*}

theorem variance (s : Finset ι) (n d : ℝ) (k : ι → ℝ) (hd : d ≠ 0)
    (cnt : (s.card : ℝ) = d) (sum : ∑ i ∈ s, k i = n+1)
    (pairs : ∑ i ∈ s, k i*(k i-1) = (n^2+n+1)/d-1) :
    ∑ i ∈ s, (k i-(n+1)/d)^2 = n*(1-1/d) := by
  have e (i : ι) : (k i-(n+1)/d)^2 =
      k i*(k i-1)+(1-2*((n+1)/d))*k i+((n+1)/d)^2 := by ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,pairs,sum,Finset.sum_const,
    nsmul_eq_mul,cnt]
  field_simp
  ring

theorem line (s : Finset ι) (n d : ℝ) (k : ι → ℝ) (hn : 0<n) (hd : 1≤d)
    (cnt : (s.card : ℝ) = d) (sum : ∑ i ∈ s, k i = n+1)
    (pairs : ∑ i ∈ s, k i*(k i-1) = (n^2+n+1)/d-1)
    (j : ι) (hj : j ∈ s) : |(k j-1)/n-1/d| ≤ (Real.sqrt n+1)/n := by
  have dp : 0<d := by linarith
  have low := Finset.single_le_sum (s:=s) (f:= fun i => (k i-(n+1)/d)^2)
    (fun i _ => sq_nonneg _) hj
  rw [variance s n d k dp.ne' cnt sum pairs] at low
  have b : |k j-(n+1)/d| ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (low.trans (by nlinarith [one_div_pos.mpr dp]))
  have a : 0 ≤ 1/d := (one_div_pos.mpr dp).le
  have c : 1/d ≤ 1 := (div_le_iff₀ dp).mpr (by linarith)
  rw [show (k j-1)/n-1/d = ((k j-(n+1)/d)+(1/d-1))/n by field_simp;ring,
    abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  exact (abs_add_le _ _).trans (add_le_add b (abs_le.mpr (by constructor <;> linarith)))

def digit (a b : ℤ) : ℤ × ℤ :=
  if a%2=1 ∧ b%2=1 then (-1,-1) else (a%2,b%2)

def half (a b : ℤ) : ℤ × ℤ := ((a-(digit a b).1)/2,(b-(digit a b).2)/2)
def norm (a b : ℤ) := a*a-a*b+b*b

theorem exactStep (a b : ℤ) :
    a=2*(half a b).1+(digit a b).1 ∧ b=2*(half a b).2+(digit a b).2 := by
  unfold half digit
  split <;> simp only <;> omega

theorem digitNorm (a b : ℤ) : norm (digit a b).1 (digit a b).2 ≤ 1 := by
  unfold digit
  have ha : 0≤a%2 := by omega
  have hb : 0≤b%2 := by omega
  have u : a%2≤1 := by omega
  have v : b%2≤1 := by omega
  interval_cases a%2 <;> interval_cases b%2 <;> decide

theorem descend (a b : ℤ) (h : 1 < norm a b) :
    norm (half a b).1 (half a b).2 < norm a b := by
  obtain ⟨u,v⟩ := exactStep a b
  have aux (x y s t : ℤ) :
      4*norm x y ≤ 2*norm (2*x+s) (2*y+t)+2*norm s t := by
    unfold norm
    nlinarith [sq_nonneg (x+s),sq_nonneg (y+t),sq_nonneg (x+s-y-t)]
  have e := aux (half a b).1 (half a b).2 (digit a b).1 (digit a b).2
  rw [← u,← v] at e
  linarith [digitNorm a b]

end LucasDigit
