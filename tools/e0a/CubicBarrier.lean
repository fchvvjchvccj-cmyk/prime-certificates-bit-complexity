import CubicWords

/-! 对稀疏特征和上界、局部查询及分裂代数的限制。 -/
namespace BitRace.Triad
open Finset

/-- a 为常数项，w 为各项在原点的贡献。 -/
theorem sparse {I : Type*} (s : Finset I) (w : I → ℝ) (a : ℝ) (D : ℕ)
    (top : 1 ≤ ∑ i ∈ s, w i) (bounded : ∀ i ∈ s, w i ≤ a)
    (rest : D*a < 1) : D < s.card := by
  by_contra! bad
  have h := top.trans (sum_le_sum bounded)
  rw [sum_const,nsmul_eq_mul] at h
  have ha : 0 ≤ a := by
    by_contra! hn
    have l := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) s.card) hn.le
    linarith
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bad) ha))) rest

theorem coeffBound {G : Type*} [Fintype G] (P c : G → ℝ)
    (nonneg : ∀ x, 0 ≤ P x) (cap : ∀ x, c x ≤ 1) :
    (∑ x, P x*c x) ≤ ∑ x, P x := by
  apply sum_le_sum
  intro x _
  exact mul_le_of_le_one_right (nonneg x) (cap x)

theorem tensorBound {q k : ℕ} (f : (Fin k → Fin 3) → Fin q)
    (inj : Function.Injective f) : 3^k ≤ q := by
  simpa using Fintype.card_le_of_injective f inj

theorem collapse {R : Type*} [CommRing R] (n z X Y : R) (zero : n=0) :
    n*(X^3-3*X*Y^2-Y^3)+3*(1+n*z)*X*Y*(X+Y)=3*X*Y*(X+Y) := by
  simp [zero]

/-- 一条完整等差类若在特征映射的一个核陪集中仍有原像，不能整类排除。 -/
theorem localCoset {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (K : Subgroup G) (x : G) :
    (∃ y ∈ K, f (x*y)=1) ↔ (f x)⁻¹ ∈ K.map f := by
  change _ ↔ ∃ y ∈ K, f y = (f x)⁻¹
  constructor
  · rintro ⟨y,hy,e⟩
    rw [map_mul] at e
    exact ⟨y,hy,(mul_eq_one_iff_inv_eq.mp e).symm⟩
  rintro ⟨y,hy,e⟩
  exact ⟨y,hy,by rw [map_mul,e,mul_inv_cancel]⟩

theorem bigPrimeUnique {x p d : ℕ} (h : x < 2*p) (hd : d ≤ x)
    (dp : 0 < d) (dv : p ∣ d) : d=p := by
  obtain ⟨k,rfl⟩ := dv
  have kn : k≠0 := by intro e; simp [e] at dp
  have kl : k < 2 := by
    by_contra! bad
    have w := Nat.mul_le_mul_left p bad
    omega
  rw [show k=1 by omega,mul_one]

end BitRace.Triad
