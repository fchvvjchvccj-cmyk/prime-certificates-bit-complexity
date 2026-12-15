import tools.e3.OrbitPair
namespace BitRace.OrbitGrid
set_option maxHeartbeats 3000000

-- 使用同一参数合并分支，保留乘根尺度的有符号项。
theorem sumExact {q t u v w B m d H L A z T : ℚ}
    (size : B=5+2*u+v+w) :
    branch m q u v A B L z T +
      branch d q u (1+w) (H+q*(3+2*u+v)-t*(1+u)-A) B (q*B-L) z T =
    z*(H-(m+d-2*q+t)*u+q*(2-w)-t)-q*u*z^2+
    (T-1/2)*(m*v+d*(1+w))+(m+d)*(T*(2+u)-B*T^2/2)-B*q*T := by
  subst B
  unfold branch
  ring

theorem unsplit {q t u v w B p H z T : ℚ}
    (size : B=5+2*u+v+w) :
    branch (p+2*q-t) (2*q) u v (H+q*(3+2*u+v)-t*(1+u)) B (q*B) z T =
    z*(H-p*u+q*(2-w)-t+q*(1-T)*(1+w-v))-q*u*z^2+
    (p+2*q-t)*((T-1/2)*v+T*(2+u)-B*T^2/2)-B*q*T := by
  subst B
  unfold branch
  ring

theorem first {u w : ℚ} (size : 2*u+w ≤ 87/100) (pos : 0≤w) :
    9/1000 < 5*(1+u)-8*u-w-537/100*35/51 := by linarith

theorem firstCost :
    (∑ i ∈ Finset.range 17, ∑ l ∈ Finset.range 3, (5-i-min i l)) = 35 := by
  decide

theorem early {u : ℚ} (small : u≤328/1000) :
    1/500 < (1+u)^2-537/100*u := by
  nlinarith [sq_nonneg (u-328/1000)]

theorem intercept {p q u w H c L z T H' L' : ℚ}
    (more : H≤H') (shift : L'≤L+2*(H'-H))
    (positive : 0≤T) (slope : T+T^2/4≤z) :
    direct p q u w H c L z T ≤ direct p q u w H' c L' z T := by
  unfold direct
  have a : 0 ≤ (H'-H)*(z-T-T^2/4) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ (L+2*(H'-H)-L')*(T/2+T^2/8) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [a,b]

-- 两个代换相容，在局部环中用乘法消去分母。
theorem bridge {R : Type*} [CommRing R] (C P Z r : R) :
    C + P*(C*Z)^2*r^2 =
    C*(1+P*(C*Z)*r)+C^2*P*(Z^2*r^2-Z*r) := by ring

end BitRace.OrbitGrid
