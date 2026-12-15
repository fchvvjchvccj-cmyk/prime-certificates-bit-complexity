import LucasSurface
import RaceGaussParity
/-! 非常值符号消去第二个差值类。只需一个素因子命中。 -/
namespace LucasOneGap
open BitRace.Gauss
variable {x y l : ℤ} {s k : ℕ}

def Gap (n l : ℤ) :=
  ∀ d : ℤ, -(n-1)<d → d<n-1 → 2*l^2 ∣ n-1-d →
    -(l-1)*d≤n → (l+1)*d≤n → ∀ r : ℤ, d^2+4*n≠r^2

theorem clear (h : 2≤l) (even : 2 ∣ l) (strict : ¬2*l ∣ x*y+1)
    (a : 1<x) (b : 1<y) (left : l ∣ x-1) (right : l ∣ y+1)
    (test : Gap (x*y) l) : False := by
  have m := Int.le_of_dvd (by omega) left
  have w := Int.le_of_dvd (by omega) right
  apply test (y-x) (by nlinarith) (by nlinarith) (parity even strict left right) _ _ (x+y) (by ring)
  · nlinarith [mul_nonneg (show 0≤l-1 by omega) (show 0≤y by omega),
      mul_le_mul_of_nonneg_right w (by omega : 0≤x)]
  · nlinarith [mul_le_mul_of_nonneg_right m (by omega : 0≤y)]

theorem oriented (h : 2≤l) (even : 2 ∣ l) (div : l ∣ x*y+1) (strict : ¬2*l ∣ x*y+1)
    (a : 1<x) (b : 1<y) (hit : l ∣ x-1 ∨ l ∣ x+1)
    (test : Gap (x*y) l) : False := by
  rcases hit with e|e
  · exact clear h even strict a b e (lift div e).1 test
  · have u : l ∣ y-1 := by
      rw [show y-1=(x+1)*y-(x*y+1) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left e _) div
    rw [mul_comm x] at strict test
    exact clear h even strict b a u e test

theorem prime {n : ℕ} (gt : 1<n) (h : 2≤l) (even : 2 ∣ l) (div : l ∣ (n:ℤ)+1)
    (strict : ¬2*l ∣ (n:ℤ)+1) (test : Gap n l)
    (hit : ∀ q : ℕ, q.Prime → q ∣ n → l ∣ (q:ℤ)-1 ∨ l ∣ (q:ℤ)+1) : n.Prime := by
  by_contra bad
  have d := n.minFac_dvd
  have p := Nat.minFac_prime (by omega : n≠1)
  have r := hit _ p d
  have ne : n.minFac ≠ n := fun e => bad (e ▸ p)
  obtain ⟨y,hy⟩ := d
  have big : 1<y := by by_contra! u; interval_cases y <;> simp only [mul_zero,mul_one] at hy <;> omega
  have a : (n:ℤ)=n.minFac*(y:ℤ) := by exact_mod_cast hy
  rw [a] at div strict test
  exact oriented h even div strict (by exact_mod_cast p.one_lt) (by exact_mod_cast big) r test

theorem joinOrders {K : Type} [Field K] {u v : K} {d : ℕ}
    (a : orderOf u=7^(k+1)) (b : orderOf v=2^(s+1))
    (f : u^d=1) (g : v^d=1) : 2^(s+1)*7^(k+1) ∣ d := by
  apply (((by decide : Nat.Coprime 2 7).pow_left (s+1)).pow_right (k+1)).mul_dvd_of_dvd_of_dvd
  · rw [←b]; exact orderOf_dvd_of_pow_eq_one g
  · rw [←a]; exact orderOf_dvd_of_pow_eq_one f
end LucasOneGap
