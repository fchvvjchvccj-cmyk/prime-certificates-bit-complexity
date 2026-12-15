import RecoverOdd

/-! 不依赖窗口位置的余量、原始随机质量比较与逐位模乘。 -/
namespace BitRace.Recover

def gap (d a b m : ℚ) :=
  4*a/(9*d) - (a*(a+1)+m*b*(b+1))/(d*(d+1)) -
  (1/1024+1/768+(1/2+6/d)/768)

theorem plain : gap 46 17 6 (1+6/768) = 377/9962496 := by norm_num [gap]

theorem layered : gap 28 10 4 (7/9+1/128+6/768)+1/(28*768) = 1/1792 := by norm_num [gap]

theorem oldSize : 0 < gap 96 35 13 (1+6/768) - 1/(96*768) := by norm_num [gap]

theorem productLoss (x y l ρ : ℚ) (hp : 0<l) (bound : x ≤ 1/l)
    (nonneg : 0≤x) (rest : y≤1) (success : ρ ≤ x*y) :
    ρ*l ≤ 1 := by
  apply (le_div_iff₀ hp).mp
  exact success.trans ((mul_le_of_le_one_right nonneg rest).trans bound)

theorem compare {i j k : ℕ} (ipos : 0 < i) (jpos : 0 < j) (lo : i+j≤k+1) :
    (2*i-2)+(2*j-2) ≤ 2*k-2 := by omega

theorem modularStep {m y a b : ℕ} (hi : a < m) (hy : y < m) (bit : b≤1) :
    2*a+b*y<3*m ∧
    (2*a+b*y)%m =
      if 2*m≤2*a+b*y then 2*a+b*y-2*m else
      if m≤2*a+b*y then 2*a+b*y-m else 2*a+b*y := by
  have h : b*y≤y := by nlinarith
  have z : 2*a+b*y<3*m := by omega
  refine ⟨z,?_⟩
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)

end BitRace.Recover
