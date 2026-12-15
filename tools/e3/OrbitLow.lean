import tools.e3.JointAgain
namespace BitRace.OrbitGrid

-- 把局部系数代回零点时，最多丢失一半赋值。
theorem half {a i c b : ℕ} (v : a ≤ b) (z : 2*i*c ≤ b) :
    a ≤ 2*(b-i*c) := by
  rw [mul_assoc] at z
  omega

-- 在矩形上，固定一行的损失和斜率分别由三角形和梯形给出。
theorem slice (T : ℚ) :
    T/2*(T/2)+(T/2)^2/2 - T^2/8 = T^2/4 ∧
    T/2 + (T/2)^2/2 = T/2+T^2/8 := by
  constructor <;> ring

def direct (p q u w H c L z T : ℚ) :=
  z*(H-p*u-q*w)-(q*u*z^2+p*w)/2+T*(1+u)*(p+q*z)-c*q*T^2/4-L*(T/2+T^2/8)

theorem low {p q u w H c L : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p*u ≤ H) (l : L ≤ 2*(p+H)) (cb : c ≤ 11/2)
    (s : u+w ≤ 229/320) (r : u+w/2 ≤ 65/128) :
    353/160*q-193/128*p ≤ direct p q u w H c L 6 2 := by
  unfold direct
  linarith only [h,l,mul_le_mul_of_nonneg_left cb hq,
    mul_le_mul_of_nonneg_left s hq,mul_le_mul_of_nonneg_left r hp]

theorem small {p q u w H c L : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p*u ≤ H) (l : L ≤ 2*(p+H)) (cb : c ≤ 11/2)
    (s : u+w ≤ 229/320) (r : u+w/2 ≤ 65/128) (ratio : 5*p ≤ 7*q) :
    61/640*q ≤ direct p q u w H c L 6 2 := by
  linarith only [ratio,low hp hq h l cb s r]

end BitRace.OrbitGrid
