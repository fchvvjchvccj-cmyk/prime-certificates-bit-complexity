import BitRace.OrbitRace

/-! Centered digits of a signed input. The two factors may have
opposite signs, so the local modulus may come from n+1. -/
namespace BitRace.Centred
variable {F D E x y k N : ℤ} {B n p : ℕ}

structure Form (n : ℕ) (N F D E : ℤ) (B : ℕ) : Prop where
  sign : |N| = (n:ℤ)
  expand : N = 1+F*D+F^2*E
  balance : 2*|D| ≤ F
  lower : 8 ≤ F
  pos : 0 < B
  cap : 8*|E| < F*B
  extra : 8*(B:ℤ)^3 ≤ F

structure Split (F D E x y k : ℤ) : Prop where
  pos : 1 ≤ |x|
  le : |x| ≤ |y|
  carry : x+y = D+F*k
  mix : x*y+k = E

theorem abs_diff (a b : ℤ) : |a-b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

theorem signed (a F : ℤ) (low : 0 ≤ F) :
    F*|a| ≤ |1+F*a|+1 ∧ |1+F*a| ≤ F*|a|+1 := by
  have eq : |F*a| = F*|a| := by rw [abs_mul,abs_of_nonneg low]
  have first := abs_diff (1+F*a) 1
  have last := abs_add_le 1 (F*a)
  rw [show 1+F*a-1 = F*a by ring,abs_one,eq] at first
  rw [abs_one,eq] at last
  exact ⟨first,by omega⟩

theorem extract (fm : Form n N F D E B) (pr : p.Prime) (dv : p ∣ n)
    (sq : p^2 ≤ n) (sign : |1+F*x| = (p:ℤ)) : ∃ y k, Split F D E x y k := by
  have fp := fm.lower
  have pp : (1:ℤ) < p := by exact_mod_cast pr.one_lt
  have a : 1 ≤ |x| := by
    by_contra! h
    have eq : x = 0 := abs_eq_zero.mp (by have := abs_nonneg x;omega)
    rw [eq,mul_zero,add_zero,abs_one] at sign
    omega
  have div : 1+F*x ∣ N := by
    rw [← abs_dvd,← dvd_abs,sign,fm.sign]
    exact Int.natCast_dvd_natCast.mpr dv
  obtain ⟨m,eq⟩ := div
  have order : (p:ℤ) ≤ |m| := by
    have le : (p:ℤ)^2 ≤ (n:ℤ) := by exact_mod_cast sq
    rw [← fm.sign,eq,abs_mul,sign,pow_two] at le
    exact le_of_mul_le_mul_left le (by omega)
  let y := D+F*E-x*m
  have e : m = 1+F*y := by
    unfold y
    linear_combination fm.expand - eq
  rw [e] at order eq
  have bound := (signed x F (by omega)).1
  rw [sign] at bound
  have top := (signed y F (by omega)).2
  have le : |x| ≤ |y| := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_left (show |y|+1 ≤ |x| by omega) (show 0 ≤ F by omega)
    nlinarith
  refine ⟨y,E-x*y,a,le,?_,by ring⟩
  apply mul_left_cancel₀ (show F ≠ 0 by omega)
  linear_combination fm.expand - eq

theorem Split.tight (s : Split F D E x y k) (fm : Form n N F D E B) (nz : k ≠ 0) :
    |x| < B ∧ |k| < B := by
  have kh : 1 ≤ |k| := by have := abs_pos.mpr nz;omega
  have xh := s.pos
  have yh := s.le
  have low := fm.lower
  have far := fm.balance
  have e : F*|k| ≤ |x|+|y|+|D| := by
    rw [← abs_of_nonneg (show 0 ≤ F by omega),← abs_mul,show F*k=x+y-D by have := s.carry;omega]
    exact (abs_diff _ _).trans (by gcongr;exact abs_add_le _ _)
  have fk : F ≤ F*|k| := by nlinarith
  have k4 : F*|k| ≤ 4*|y| := by omega
  have up : |x| * |y| ≤ |E|+|k| := by
    rw [← abs_mul,show x*y=E-k by have := s.mix;omega]
    exact abs_diff _ _
  have hi : F*|k| * |x| ≤ 8*|E| := by
    have a := mul_le_mul_of_nonneg_right k4 (abs_nonneg x)
    have b : 8*|k| ≤ F*|k| * |x| := by
      have p := mul_le_mul_of_nonneg_right low (abs_nonneg k)
      nlinarith [mul_le_mul_of_nonneg_right p (abs_nonneg x)]
    nlinarith
  have end' := hi.trans_lt fm.cap
  have wide : |k| ≤ |k| * |x| := by nlinarith
  have long : |x| ≤ |k| * |x| := by nlinarith
  have out : |k| * |x| < (B:ℤ) := lt_of_mul_lt_mul_left (by rwa [← mul_assoc]) (by omega : 0 ≤ F)
  exact ⟨long.trans_lt out,wide.trans_lt out⟩

end BitRace.Centred
