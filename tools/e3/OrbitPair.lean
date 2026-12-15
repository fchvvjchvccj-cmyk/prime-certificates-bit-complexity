import tools.e3.OrbitHigh
namespace BitRace.OrbitGrid
set_option maxHeartbeats 1500000

-- 在两个分支上的首项积和倒数端点积相等。以下核验代换，不假设分母可逆。
theorem reciprocal {R : Type*} [CommRing R] (A B D K r : R) :
    K^2*(A*r^2+B*r+D) =
    A*(1+K*r)^2+(K*B-2*A)*(1+K*r)+(A-K*B+K^2*D) := by ring

theorem fixed {R : Type*} [CommRing R] {A M n f : R}
    (root : A*f^2+M*f+n*A=0) :
    A*(f^2+n) = -M*f := by linear_combination root

-- 赋值和为三，错开两次会在零点产生两个一次项。
theorem align {a b d e : ℕ} (ab : a+b=3) (de : d+e=3)
    (x : a≤2) (y : b≤2) (z : d≤2) (w : e≤2)
    (single : ¬(a≠d ∧ b≠e)) :
    (a=2 ∧ d=2) ∨ (b=2 ∧ e=2) := by omega

theorem cubic {u v B H m : ℚ} (hu : 328/1000≤u) (ub : u≤435/1000)
    (mb : 0 ≤ m) (mu : m≤18) (hb : B≤637/100)
    (h : 3*(1+u)+v+1/2 ≤ H) :
    1/10 ≤ branch m 2 u v H B B 1 (1/2) := by
  unfold branch
  have a : 0 ≤ (18-m)*(u-328/1000) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ m*(435/1000-u) := mul_nonneg mb (by linarith)
  have c : 0 ≤ m*(637/100-B) := mul_nonneg mb (by linarith)
  linarith only [h,hb,a,b,c,hu,ub,mu,mb]

theorem square {u v B H m : ℚ} (hu : 328/1000≤u) (ub : u≤435/1000)
    (vs : 2*u+v≤187/100)
    (mb : 0 ≤ m) (mu : m≤8) (hb : B≤637/100)
    (h : 2*(1+u)+1+v+1/2 ≤ H) :
    1/50 ≤ branch m 2 u v H B B 1 (2/5) := by
  unfold branch
  have b : 0 ≤ m*(435/1000-u) := mul_nonneg mb (by linarith)
  have c : 0 ≤ m*(637/100-B) := mul_nonneg mb (by linarith)
  have d : 0 ≤ m*(187/100-2*u-v) := mul_nonneg mb (by linarith)
  have a : 0 ≤ (8-m)*(u-328/1000) := mul_nonneg (by linarith) (by linarith)
  linarith only [h,hb,a,b,c,d,hu,ub,mu,mb,vs]

theorem fresh {q u v B H m : ℚ} (hu : 328/1000≤u) (ub : u≤435/1000)
    (vs : v≤1214/1000) (vv : 1/2≤v) (l : 1≤q)
    (mb : 1 ≤ m) (hb : B≤637/100) (hx : m*u≤H) (hy : q*v≤H) :
    1/20 ≤ branch m q u v H B 0 1 (1/2) := by
  unfold branch
  have a : 0 ≤ m*(u-328/1000) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ m*(435/1000-u) := mul_nonneg (by linarith) (by linarith)
  have c : 0 ≤ (m+q)*(637/100-B) := mul_nonneg (by linarith) (by linarith)
  have d : 0 ≤ q*(1214/1000-v) := mul_nonneg (by linarith) (by linarith)
  have e : 0 ≤ q*(v-1/2) := mul_nonneg (by linarith) (by linarith)
  rcases le_total m 3 with hm|hm <;> linarith only [a,b,c,d,e,mb,l,hx,hy,hm]

end BitRace.OrbitGrid
