import RaceLift

/-! 第四十轮。筛分母替换、真实阶及三重卷积的局部不等式。 -/
namespace BitRace.Screen

/-- 去掉 p 的两种截断和满足 B ≤ A。交叉相乘后余量就是 A-B。 -/
theorem changePrime (p A B old new : ℚ)
    (trunc : B ≤ A)
    (before : (p-2)*old = (p-2)*A + 2*B)
    (after : (p-1)*new = (p-1)*A + B) :
    (p-2)*old ≤ (p-1)*new := by
  rw [before, after]
  linarith

/-- 奇异级数取平均时，已整除 T 的局部因子与新因子之比。 -/
theorem localRatio (p : ℚ) (hp : 2 < p) :
    (p-1)/(p-2) = p/(p-1)*(1+1/(p*(p-2))) := by
  have a : p-2 ≠ 0 := by linarith
  have b : p-1 ≠ 0 := by linarith
  have c : p ≠ 0 := by linarith
  field_simp
  ring

/-- 选阶最后一步若超过阈值，所添因子必大。 -/
theorem lastLarge {m L u p : ℕ} (hm : m < L) (fail : L*u < m*p) : u < p := by
  exact lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul hm.le h)) fail

theorem twoEnough {u L p q : ℕ} (budget : L ≤ u*u) (a : u ≤ p) (b : u ≤ q) :
    L ≤ p*q := budget.trans (Nat.mul_le_mul a b)

/-- 偶半次时只能保证有效奇部保留。 -/
theorem keep {M e h d m : ℕ} (odd : M.Coprime 2) (cop : M.Coprime h)
    (active : M ∣ e) (signed : e ∣ h*d*2) (upper : d ∣ m) :
    M ∣ d ∧ d ∣ m :=
  ⟨cop.dvd_of_dvd_mul_left (odd.dvd_of_dvd_mul_right (active.trans signed)), upper⟩

/-- 粗上界在 x≥0 上递减，必须排除负顶点。 -/
theorem ratio (x : ℚ) (hx : 0 ≤ x) :
    let g : ℚ := 711/2500
    8*(174/100)*max 0 (376/1000-1248/1000*g-248/1000*x)*
      (1/(4*g^2)+x/(2*g^3)) < 91/100 := by
  dsimp
  rcases max_choice (0:ℚ) (376/1000-1248/1000*(711/2500)-248/1000*x) with h|h
  · rw [h]
    norm_num
  · rw [h]
    norm_num
    field_simp
    nlinarith [sq_nonneg x]

/-- 设 n,l 为两个标签组的实际指数。容许各少 0.00023。 -/
theorem triple (v s n l : ℚ) (lo : 49/100 ≤ v) (hi : v ≤ 62/100)
    (hs : s = max (52/100) (v+1/1000))
    (hn : 2*s/5-23/100000 ≤ n) (hn' : n ≤ 2*s/5)
    (hl : 3*s/5-23/100000 ≤ l) (hl' : l ≤ 3*s/5) :
    let m := 1-n-l
    let θ : ℚ := 7/32
    let e : ℚ := 1/2000
    e ≤ n ∧ n+l ≤ 2/3-5*e ∧ l+e ≤ m ∧ m+e ≤ v ∧ v+e ≤ n+l ∧
    2*n+3*l+e ≤ 1+v ∧ (7-4*θ)*n+(4-θ)*l+e ≤ 2-2*θ+(2+θ)*v := by
  dsimp
  rcases max_choice (52/100:ℚ) (v+1/1000) with h|h <;> rw [h] at hs <;>
    have h1 := le_max_left (52/100:ℚ) (v+1/1000) <;>
    have h2 := le_max_right (52/100:ℚ) (v+1/1000) <;>
    rw [h] at h1 h2 <;> constructor <;> repeat' first | constructor | linarith

#print axioms changePrime
#print axioms localRatio
#print axioms lastLarge
#print axioms twoEnough
#print axioms keep
#print axioms ratio
#print axioms triple
end BitRace.Screen
