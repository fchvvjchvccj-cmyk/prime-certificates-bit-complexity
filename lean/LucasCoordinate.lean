import LucasIdeal

/-! 三次循环环上以一项坐标的乘积替代完整范数积。
底环允许零因子，乘积非零的方向不逐项拆开。 -/
namespace LucasIdeal
open Finset
variable {R S : Type*} [CommRing R] [CommRing S] {u v : R} {M n : ℕ}

/-- 当 M 可逆时，两项 M 次单位根之差生成幂等理想。 -/
theorem stable (pos : 0 < M) (unit : IsUnit (M : R))
    (hu : u^M = 1) (hv : v^M = 1) : (u-v)^2 ∣ u-v := by
  let g := ∑ i ∈ range M, u^i*v^(M-1-i)
  have vanish : g*(u-v) = 0 := by unfold g;rw [geom_sum₂_mul,hu,hv,sub_self]
  have hd : u-v ∣ (M:R)*v^(M-1)-g := by
    unfold g
    rw [← geom_sum₂_self,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_sub_comm.mpr (sub_dvd_pow_sub_pow u v i)) _
  have vu : IsUnit v := isUnit_of_dvd_unit (dvd_pow_self _ pos.ne') (by rw [hv];exact isUnit_one)
  have hh := mul_dvd_mul hd (dvd_refl (u-v))
  rw [← sq,sub_mul _ g,vanish,sub_zero] at hh
  exact (unit.mul (vu.pow (M-1))).dvd_mul_left.mp hh

theorem normSupport (pos : 0 < M) (unit : IsUnit (M : R))
    (hu : u^M = 1) (hv : v^M = 1) (co : n.Coprime M) :
    Same ((u-v)*(u^n-v^n)*(u^(n*n)-v^(n*n))) (u-v) := by
  have hd := stable pos unit hu hv
  have h3 : (u-v)^2*(u-v) ∣ u-v :=
    dvd_trans (mul_dvd_mul_right hd _ ) (by rw [← sq];exact hd)
  have h := power hu hv co
  have h' := power hu hv (co.mul_left co)
  exact ⟨dvd_trans (mul_dvd_mul (by rw [sq];exact mul_dvd_mul (dvd_refl _) h.1) h'.1) h3,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _⟩

variable [Algebra S R]

/-- 任意一项线性读数均为范数的倍数。范数等式由实际三共轭环接口提供。 -/
theorem coordinate (pos : 0 < M) (unit : IsUnit (M : R))
    (hu : u^M = 1) (hv : v^M = 1) (co : n.Coprime M) (D : S)
    (formula : algebraMap S R D = (u-v)*(u^n-v^n)*(u^(n*n)-v^(n*n)))
    (read : R →ₗ[S] S) : D ∣ read (u-v) := by
  have h := (normSupport pos unit hu hv co).1
  rw [← formula] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨read a,by rw [ha,← Algebra.smul_def,map_smul,smul_eq_mul]⟩

theorem coordinateProduct {ι : Type*} (s : Finset ι) (D c : ι → S)
    (divide : ∀ i ∈ s, D i ∣ c i) :
    ((∏ i ∈ s, c i) ≠ 0 → (∏ i ∈ s, D i) ≠ 0) ∧
    (IsUnit (∏ i ∈ s, c i) → IsUnit (∏ i ∈ s, D i)) := by
  have h := prod_dvd_prod_of_dvd D c divide
  exact ⟨fun hc he => hc (zero_dvd_iff.mp (he ▸ h)),isUnit_of_dvd_unit h⟩

end LucasIdeal
