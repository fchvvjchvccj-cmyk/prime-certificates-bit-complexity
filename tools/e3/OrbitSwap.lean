import tools.e3.OrbitTable
namespace BitRace.OrbitGrid
set_option maxHeartbeats 1000000

-- 分式变换的分子、分母，迭代两次后恢复同一根。
theorem involution {R : Type*} [CommRing R] (P C E r : R) :
    C*(1+P*E*r)-(C-E*r)=(1+P*C)*E*r ∧
    (1+P*E*r)+P*(C-E*r)=1+P*C := by
  constructor <;> ring

theorem locus {R : Type*} [CommRing R] (P C Z r : R) :
    C-C*Z*r=C*(1-Z*r) ∧ 1+P*(C*Z)*r=1+C*(P*Z*r) := by
  constructor <;> ring

-- 已剥走纯 x 因子的拉回高度。
theorem total {p q t u v H A D i l : ℚ} (deg : i+l=p+2*q-t)
    (growth : t-q ≤ H-p*u) (lower : H+q*(3+2*u+v)-t*(1+u) ≤ A+D) :
    (i+l)*u+q*(2+v) ≤ A+D := by
  rw [deg]
  linarith only [growth,lower]

-- 由和的下界和差的等式得到公共的未知增量。
theorem common {A D h g : ℚ} (sum : h≤A+D) (diff : D-A=g) :
    ∃ x : ℚ, 0≤x ∧ A=(h-g)/2+x ∧ D=(h+g)/2+x := by
  exact ⟨(A+D-h)/2,by linarith,by linarith,by linarith⟩

theorem shift {i l H K x L M c d : ℚ} (cross : M-L=d*c)
    (left : L ≤ i+(H+x)) (right : M ≤ l+(K+x)) :
    L ≤ min (i+H) (l+K-d*c)+x ∧ M ≤ min (l+K) (i+H+d*c)+x := by
  constructor <;> rw [← sub_le_iff_le_add] <;> apply le_min <;> linarith

theorem transfer {m q u v H B k z T c L J x A : ℚ} (hx : 0≤x)
    (cost : A≤L+x) (pos : 0≤J) (cut : J≤z) :
    branch m q u v H B (k*B) z T + gain m q u c L z J ≤
    branch m q u v (H+x) B (k*B) z T + gain m q u c A z J := by
  unfold branch gain
  linarith only [mul_le_mul_of_nonneg_left cost pos,mul_le_mul_of_nonneg_right cut hx]

theorem first110 {u w : ℚ} (lo : 3/10≤u) (band : 2*u+w≤17/16) :
    3/200 < 7*(1+u)-21*u/2-2*w-551/100*100/110 := by linarith

theorem cost110 : (∑ i ∈ Finset.range 22, ∑ h ∈ Finset.range 5,
    (7-i-min i h))=100 := by decide

theorem digit {u v w : ℚ} (size : 2*u+v+w≤151/100)
    (pos : 0≤w) (wide : 17/16≤2*u+w) :
    v≤179/400 ∧ 5*u+3*v≤4-1/800 := by
  constructor <;> linarith

end BitRace.OrbitGrid
