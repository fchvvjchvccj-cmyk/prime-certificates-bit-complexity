import tools.e3.OrbitSwap
namespace BitRace.Apex
set_option maxHeartbeats 1200000

def phi (u v B c : ℚ) :=
  3/8*(2+u+v)+1/2*(1+u)-(2*u+v)/2-
  B*(3*(3/8)^2/2-(3/8)^3/3)/2-c*(1/2)^2/4

theorem uniform {u v B c : ℚ} (hu : u+v ≤ 3/2) (hb : B ≤ 7) (hc : c ≤ 6) :
    11/1024 ≤ phi u v B c := by
  unfold phi
  linarith

theorem difficult : phi (2/5) (3/5) 7 6 = 75/1024 := by norm_num [phi]

def total (h u v : ℚ) :=
  let D := (2*h+1)*(h+1)
  let a := 3*h/8
  let b := h/2
  D*(a*(2+u+v)+b*(1+u)-h*u-h*v/2)
  -7*a*(a+1)*(9*h+5-2*a)/6-6*(h+1)*b*(b+1)/2

theorem exact (h u v : ℚ) :
    total h u v = h*(11*h^2-1788*h-1344)/512+
    h*(2*h+1)*(h+1)*(3/2-u-v)/8 := by
  unfold total
  ring

theorem finite {u v : ℚ} (hu : u+v ≤ 3/2) :
    5733/2 ≤ total 168 u v := by
  rw [exact]
  linarith

-- 逐项无穷远次数。上下两个界交于半整数时使用向上取整。
theorem degree {i j m n d l A g : ℤ} (h₁ : A ≤ m)
    (h₂ : A ≤ n-d-l+2*j) (h₃ : g ≤ A-(j-i)) (ij : i ≤ j) :
    g ≤ m-max 0 ((m+l+d-n+1)/2-i) := by omega

theorem pair (m n d l : ℤ) :
    l ≤ (m+l+d-n+1)/2 + (n+l-d-m+1)/2 := by omega

theorem weight {a i m g v H L : ℚ} (hi : 0 ≤ i) (hv : 0 ≤ v)
    (h : g ≤ m-max 0 (a-i)) (bound : L ≤ g+H-i*v) :
    L ≤ m+H-a*min 1 v := by
  have hb := le_max_left (0:ℚ) (a-i)
  have hd := le_max_right (0:ℚ) (a-i)
  have hp : 0 ≤ min 1 v := le_min (by norm_num) hv
  linarith only [h,bound,mul_le_mul_of_nonneg_right hd hp,
    mul_le_mul_of_nonneg_left (min_le_left (1:ℚ) v) hb,
    mul_le_mul_of_nonneg_left (min_le_right (1:ℚ) v) hi]

end BitRace.Apex
