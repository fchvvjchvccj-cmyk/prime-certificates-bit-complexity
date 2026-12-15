import LucasScale
import CubicLocal

/-! 三次域的平方极化、参数多项式的根及实际阶的局部门槛。 -/
namespace LucasObstruction
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem polar (f : L →ₗ[K] K) (x y : L) :
    f ((x+y)^2) - f (x^2) - f (y^2) = 2*f (x*y) := by
  rw [show (x+y)^2=x^2+y^2+(x*y+x*y) by ring,map_add,map_add,map_add]
  ring

/-- 两个线性读数有共同非零核，乘法配对没有。 -/
theorem noProduct [FiniteDimensional K L] (dim : Module.finrank K L = 3)
    (char : (2 : K) ≠ 0) (f g a b : L →ₗ[K] K) (nf : f ≠ 0) (c d e : K)
    (eq : ∀ x : L, f (x^2) = (a x+c)*(b x+d)+g x+e) : False := by
  have inj : Function.Injective (a.prod b) := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    have ax : a x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have bx : b x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    change x = 0
    by_contra nx
    apply nf
    ext y
    have h := polar f x (y/x)
    rw [mul_div_cancel₀ _ nx,eq,eq,eq,map_add,map_add,map_add,ax,bx] at h
    have z := eq 0
    simp only [zero_pow (by decide : 2 ≠ 0),map_zero] at z
    change f y = 0
    apply (mul_eq_zero.mp (show 2*f y=0 by linear_combination -h+z)).resolve_left char
  have bad := LinearMap.finrank_le_finrank_of_injective inj
  rw [dim,Module.finrank_prod,Module.finrank_self] at bad
  omega

theorem polyRoot (t x : K[X]) (ht : 0 < t.natDegree)
    (h : x^3-t*x^2-(t+3)*x-1=0) : False := by
  have u : IsUnit x := by
    apply isUnit_of_dvd_one
    refine ⟨x^2-t*x-(t+3),?_⟩
    linear_combination -h
  obtain ⟨k,_,rfl⟩ := Polynomial.isUnit_iff.mp u
  have nz : k^2+k ≠ 0 := by
    intro q
    have z : k*(k+1) = 0 := by linear_combination q
    rcases mul_eq_zero.mp z with a|a
    · simp [a] at h
    · have b : k = -1 := by linear_combination a
      rw [b,map_neg,map_one] at h
      exact one_ne_zero (show (1:K[X])=0 by linear_combination h)
  have e : C (k^3-3*k-1) = t*C (k^2+k) := by
    simp only [map_add,map_mul,map_sub,map_one,map_ofNat,map_pow]
    linear_combination h
  have w := congrArg natDegree e
  rw [natDegree_C,natDegree_mul (by intro b;simp [b] at ht)
    (by exact fun h => nz (C_injective (h.trans (map_zero C).symm))),natDegree_C] at w
  omega

theorem rationalRoot {E : Type*} [Field E] [Algebra K[X] E] [IsFractionRing K[X] E]
    (t : K[X]) (ht : 0 < t.natDegree) (x : E)
    (h : x^3-algebraMap K[X] E t*x^2-(algebraMap K[X] E t+3)*x-1=0) : False := by
  have u : IsIntegral K[X] x := by
    refine ⟨X^3-C t*X^2-C (t+3)*X-1,?_,?_⟩
    · monicity!
    · simpa [map_ofNat] using h
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp u
  apply polyRoot t y ht
  apply IsFractionRing.injective K[X] E
  simpa [map_ofNat] using h

theorem threshold {d g m : ℕ} (hm : m ≠ 0) (hd : d ∣ m) (hg : g ∣ m) (bad : ¬d ∣ g) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m/g ∧ r^(g.factorization r+1) ∣ d := by
  have pd := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)
  have pg := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hm)
  rw [← Nat.factorization_le_iff_dvd pd.ne' pg.ne',Finsupp.le_def] at bad
  push Not at bad
  obtain ⟨r,h⟩ := bad
  have pr : r.Prime := by
    by_contra np
    rw [Nat.factorization_eq_zero_of_not_prime d np] at h
    omega
  refine ⟨r,pr,?_,(pr.pow_dvd_iff_le_factorization pd.ne').mpr h⟩
  have e := (Nat.factorization_le_iff_dvd pd.ne' hm).mpr hd r
  rw [pr.dvd_iff_one_le_factorization (by
    exact (Nat.div_pos (Nat.le_of_dvd (by omega) hg) pg).ne'),
    Nat.factorization_div hg,Finsupp.tsub_apply]
  omega

end LucasObstruction
