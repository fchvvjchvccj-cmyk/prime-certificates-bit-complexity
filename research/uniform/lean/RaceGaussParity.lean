import RaceGaussTable

/-! n+1 的精确二进指数使两个商奇偶相反，提升后的差距可再翻倍。 -/
namespace BitRace.Gauss

theorem parity {x y a : ℤ} (even : 2 ∣ a) (exactA : ¬2*a ∣ x*y+1)
    (hx : a ∣ x-1) (hy : a ∣ y+1) : 2*a^2 ∣ x*y-1-(y-x) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have g : x*y+1=a*(v-u+a*(u*v)) := by
    linear_combination y*hu+(1+a*u)*hv
  have h : ¬(2:ℤ) ∣ v-u := by
    intro e
    apply exactA
    rw [g,mul_comm (2:ℤ)]
    exact mul_dvd_mul_left _ (dvd_add e (dvd_mul_of_dvd_left even _))
  have uv : 2 ∣ u*v := by
    by_cases w : 2 ∣ u
    · exact dvd_mul_of_dvd_left w _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ v) _
  rw [show x*y-1-(y-x)=(x-1)*(y+1) by ring,hu,hv,
    show a*u*(a*v)=u*v*a^2 by ring]
  exact mul_dvd_mul_right uv _

theorem stronger {n a b h : ℤ} (ha : 0<a) (hb : 0<b)
    (even : 2 ∣ a) (strict : ¬2*a ∣ n+1)
    (test : ∀ d : ℤ, -(n-1)<d → d<n-1 →
      ((2*(a*b)^2 ∣ n-1-d ∧ -(a*b-1)*d≤n ∧ (a*b+1)*d≤n) ∨
       (2*a^2 ∣ n-1-d ∧ b ∣ d-1 ∧ -h*d≤n ∧ h*d≤n)) →
      ∀ r : ℤ, d^2+4*n≠r^2)
    (x y : ℤ) (eq : n=x*y) (hx : 1<x) (hy : 1<y)
    (bounds :
      (a*b ∣ x-1 ∧ a*b ∣ y+1 ∧ a*b+1≤x ∧ a*b-1≤y) ∨
      (a ∣ x-1 ∧ a ∣ y+1 ∧ b ∣ y-x-1 ∧ h≤x ∧ h≤y ∧ 0≤h)) : False := by
  subst n
  apply test (y-x) (by nlinarith) (by nlinarith) _ (x+y) (by ring)
  rcases bounds with ⟨l,r,z,w⟩|⟨l,r,d,z,w,p⟩
  · have ne : ¬2*(a*b) ∣ x*y+1 := by
      rw [←mul_assoc];exact fun t => strict ((dvd_mul_right ..).trans t)
    have m : 0≤a*b-1 := by have := mul_pos ha hb;omega
    left
    refine ⟨parity (dvd_mul_of_dvd_left even _) ne l r,?_,?_⟩
    · nlinarith [mul_nonneg m (by omega : 0≤y),mul_le_mul_of_nonneg_right w (by omega : 0≤x)]
    · nlinarith [mul_le_mul_of_nonneg_right z (by omega : 0≤y)]
  · right
    refine ⟨parity even strict l r,d,?_,?_⟩ <;> nlinarith

end BitRace.Gauss
