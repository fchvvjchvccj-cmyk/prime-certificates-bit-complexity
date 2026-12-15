import LucasBalanced
/-! 七次互反的扫描计费桥。各复嵌入的正负变差必须在同一串相加。 -/
namespace LucasSeventh
open Finset

theorem carry (d A y : ℤ) (odd : d%2=1) (exactDiv : d*y=A) :
    A%2=y%2 ∧ (A-d*(A%2))/2=d*(y/2) :=
  ⟨(LucasBalanced.oddDigit d A y odd exactDiv).2.symm,
   (LucasBalanced.oddDigit d A y odd exactDiv).1⟩

theorem variation {m : ℕ} (x : ℕ → ℝ) :
    (∑ i ∈ range m, max (x i-x (i+1)) 0) =
      (∑ i ∈ range m, max (x (i+1)-x i) 0)+x 0-x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    rcases le_total (x m) (x (m+1)) with h|h
    · rw [max_eq_right (by linarith : x m-x (m+1)≤0),max_eq_left (by linarith : 0≤x (m+1)-x m)]
      ring
    · rw [max_eq_left (by linarith : 0≤x m-x (m+1)),max_eq_right (by linarith : x (m+1)-x m≤0)]
      ring

theorem budget {m : ℕ} (x : Fin 6 → ℕ → ℝ) (c : ℝ)
    (start : ∑ j, x j 0 ≤ c) (last : 0 ≤ ∑ j, x j m)
    (grow : ∀ j, (∑ i ∈ range m, max (x j (i+1)-x j i) 0) ≤ c) :
    (∑ j, ∑ i ∈ range m, max (x j i-x j (i+1)) 0) ≤ 7*c := by
  simp_rw [variation]
  rw [sum_sub_distrib,sum_add_distrib]
  have h := sum_le_sum (s:=univ) (fun j _ => grow j)
  simp at h
  linarith

theorem factor (a b c d : ℤ) :
    7*((a+d)^2-a^2)-((b+d)^2-b^2)+c = 2*d*(7*a-b)+6*d^2+c := by ring

theorem half (a b c q : ℤ) :
    a+(2*q+1)*b+(2*q+1)^2*c =
      (a+q*(2*b)+q^2*(4*c))+b+4*q*c+c := by ring

theorem ratio (x y e : ℝ) (h : 0<y)
    (p : |28*x-27*y|≤e) : |x/y-27/28|≤e/(28*y) := by
  rw [show x/y-27/28=(28*x-27*y)/(28*y) by field_simp,abs_div,
    abs_of_pos (show 0<28*y by positivity)]
  exact div_le_div_of_nonneg_right p (by positivity)
end LucasSeventh
