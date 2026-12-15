import tools.e3.CrushLocal
namespace BitRace.Crush

/-- 幂的两个坐标。不把递归定义当作快速计算程序。 -/
def coeff (n : ℕ) : ℕ → ZMod n × ZMod n
  | 0 => (1,0)
  | i+1 => let (a,b) := coeff n i; (3*a+6*b,a+3*b)

theorem evaluate {n : ℕ} {K : Type} [Field K]
    (f : ZMod n →+* K) (z : K) (s : z^2=6) (i : ℕ) :
    (3+z)^i=f (coeff n i).1 + f (coeff n i).2*z := by
  induction i with
  | zero => simp [coeff]
  | succ i ih =>
    rw [pow_succ,ih]
    simp only [coeff,map_add,map_mul,map_ofNat]
    linear_combination f (coeff n i).2*s

theorem clean {n q m : ℕ} {K : Type} [Field K] [CharP K q] (pr : q.Prime)
    (cp : n.Coprime 2730) (dv : q ∣ n) (hd : m ∣ 2730^9) : (m:K) ≠ 0 := by
  intro z
  have c : q ∣ 2730 := pr.dvd_of_dvd_pow (((CharP.cast_eq_zero_iff K q m).mp z).trans hd)
  exact pr.not_dvd_one (by rw [← cp.gcd_eq_one]; exact Nat.dvd_gcd dv c)

theorem fixed {n C D : ℕ} (b : 1<n) (l : n-1=6*C) (r : n+1=8*D)
    (cp : n.Coprime 2730) (check : coeff n n=(3,-1)) : Witness n C D := by
  intro q pr dv
  let : Fact q.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod q)
  let f := (algebraMap (ZMod q) K).comp (ZMod.castHom dv (ZMod q))
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (6:K) (by decide : 0 < (2:ℕ))
  have u := evaluate f z h n
  have v := evaluate f (-z) (by rw [neg_sq,h]) n
  rw [check] at u v
  simp only [map_ofNat,map_neg,map_one] at u v
  have a : (3:K)≠0 := by exact_mod_cast clean (K:=K) (m:=3) pr cp dv (by decide)
  have w : (728:K)≠0 := by exact_mod_cast clean (K:=K) (m:=728) pr cp dv (by decide)
  have t : (92198400:K)≠0 := by exact_mod_cast clean (K:=K) (m:=92198400) pr cp dv (by decide)
  exact recover b l r a w t (3+z) (3+ -z) (by ring) (by linear_combination -h)
    (by linear_combination u) (by linear_combination v)
end BitRace.Crush
