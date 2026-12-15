import LucasSparse
/-! 有符号余数递推。行列式控制每步收缩。 -/
namespace LucasSparseWalk
variable {A d x t P r u v w : ℤ} {i h : ℕ}

def term (A d x : ℤ) : ℕ → ℤ
  | 0 => d
  | 1 => x
  | j+2 => 3*term A d x j-A*term A d x (j+1)

def scale : ℕ → ℤ
  | 0 => 1
  | j+1 => 2^j*scale j

theorem det (eq : x^2+d*A*x=3*d^2+t) (j : ℕ) :
    term A d x (j+1)^2-term A d x j*term A d x (j+2)=(-3)^j*t := by
  induction j with
  | zero => simp only [term,pow_zero,one_mul];linear_combination eq
  | succ j ih =>
    rw [show j+1+2=j+2+1 by omega,show term A d x (j+2+1)=
      3*term A d x (j+1)-A*term A d x (j+2) by rw [term],pow_succ]
    rw [show term A d x (j+2)=3*term A d x j-A*term A d x (j+1) by rw [term]] at ih ⊢
    linear_combination -3*ih

theorem tick (ht : 1≤ |t|) (hv : 1≤ |v|) (hw : 1≤ |w|)
    (eq : v^2-u*w=(-3)^i*t)
    (small : P* |t| * |v|≤2^i* |u|) (big : (6:ℤ)^i*2≤P) :
    P* |t| * |w|≤2^(i+1)* |v| := by
  have bd : |u| * |w| ≤ |v|^2+3^i* |t| := by
    rw [←abs_mul,show u*w=v^2-(-3)^i*t by linarith]
    have e := abs_sub (v^2) ((-3)^i*t)
    rw [abs_of_nonneg (sq_nonneg v),abs_mul,abs_pow,abs_neg,abs_of_nonneg (by decide : (0:ℤ)≤3)] at e
    rw [sq_abs];exact e
  have e : 2*(2:ℤ)^i*3^i≤P := by
    rw [mul_assoc,←mul_pow];norm_num;linarith
  have f : 2*2^i*3^i* |t| ≤ P* |t| * |v| * |w| := by
    have pp : 0<P := lt_of_lt_of_le (by positivity) big
    exact le_trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))
      (le_trans (le_mul_of_one_le_right (by positivity) hv)
        (le_mul_of_one_le_right (by positivity) hw))
  apply le_of_mul_le_mul_left _ (show 0< |v| by omega)
  rw [pow_succ]
  nlinarith only [f,mul_le_mul_of_nonneg_right small (abs_nonneg w),
    mul_le_mul_of_nonneg_left bd (show (0:ℤ)≤2^i by positivity)]

theorem shrink (eq : x^2+d*A*x=3*d^2+t) (ht : 1≤ |t|)
    (start : P* |t| * |x|≤d) (size : ∀ j<h, (6:ℤ)^j*2≤P)
    (safe : ∀ j≤h, 1≤ |term A d x j|) (j : ℕ) (hj : j<h) :
    P* |t| * |term A d x (j+1)|≤2^j* |term A d x j| := by
  induction j with
  | zero => simpa only [term,pow_zero,one_mul] using start.trans (le_abs_self d)
  | succ j ih =>
    exact tick ht (safe _ (by omega)) (safe _ (by omega)) (det eq j)
      (ih (by omega)) (size j (by omega))

theorem descent (eq : x^2+d*A*x=3*d^2+t) (ht : 1≤ |t|)
    (hd : 0<d) (hp : 0<P) (start : P* |t| * |x|≤d)
    (size : ∀ j<h-1, (6:ℤ)^j*2≤P)
    (safe : ∀ j≤h, 1≤ |term A d x j|) (stop : scale h*d<P^h) : False := by
  have near (j : ℕ) (hj : j<h) :
      P* |t| * |term A d x (j+1)|≤2^j* |term A d x j| := by
    cases j with
    | zero => simpa only [term,pow_zero,one_mul] using start.trans (le_abs_self d)
    | succ j =>
      exact tick ht (safe _ (by omega)) (safe _ (by omega)) (det eq j)
        (shrink eq ht start size (fun i hi => safe i (by omega)) j (by omega)) (size j (by omega))
  have go (j : ℕ) (hj : j≤h) : P^j* |term A d x j| ≤ scale j*d := by
    induction j with
    | zero => simp [term,scale,abs_of_pos hd]
    | succ j ih =>
      have v := near j hj
      have a := le_mul_of_one_le_right hp.le ht
      have b := (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans v
      rw [scale,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤P^j by positivity),
        mul_le_mul_of_nonneg_left (ih (by omega)) (show (0:ℤ)≤2^j by positivity)]
  exact (not_le_of_gt stop) ((le_mul_of_one_le_right (by positivity) (safe h le_rfl)).trans
    (go h le_rfl))
end LucasSparseWalk
