import BitRace.SeedRace

/-! At a first modulus where the cyclic subgroup is proper, the
contrast has mean zero along every nonzero step. The step need not
be invertible. -/
namespace BitRace.ShortSeeds.Fiber
open Finset

variable {M D : ℕ} [NeZero M] {g : ZMod M}

def Earlier (g : ZMod M) := ∀ d : ℕ, 1 < d → d < M → ∀ h : d ∣ M,
  ∀ u : (ZMod d)ˣ, member (ZMod.castHom h (ZMod d) g) u

theorem step_solution (δ z : ZMod M)
    (h : ZMod.castHom (Nat.gcd_dvd_right δ.val M) (ZMod (Nat.gcd δ.val M)) z = 0) :
    ∃ t : ZMod M, z = t*δ := by
  let d := Nat.gcd δ.val M
  let φ := ZMod.castHom (Nat.gcd_dvd_right δ.val M) (ZMod d)
  have zero : (z.val : ZMod d) = 0 := by
    rw [← map_natCast φ z.val,ZMod.natCast_zmod_val]
    exact h
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp zero
  refine ⟨(k:ZMod M)*δ⁻¹,?_⟩
  calc
    _ = (z.val:ZMod M) := (ZMod.natCast_zmod_val _).symm
    _ = (d:ZMod M)*k := by rw [hk,Nat.cast_mul]
    _ = _ := by rw [mul_assoc,mul_comm δ⁻¹,ZMod.mul_inv_eq_gcd,mul_comm]

theorem match_unit (prev : Earlier g) (u : (ZMod M)ˣ) (δ : ZMod M) (nz : δ ≠ 0) :
    ∃ k : ℕ, ∃ t : ZMod M, (u:ZMod M)-g^k = t*δ := by
  let d := Nat.gcd δ.val M
  have pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  have size : d < M := (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (fun h => nz ((ZMod.val_eq_zero _).mp h))) (Nat.gcd_dvd_left δ.val M)).trans_lt δ.val_lt
  let h : d ∣ M := Nat.gcd_dvd_right _ _
  let φ := ZMod.castHom h (ZMod d)
  have cover : ∃ k : ℕ, (φ g)^k = φ u := by
    by_cases hd : 1 < d
    · obtain ⟨v,hv⟩ := u.isUnit.map φ
      rw [← hv]
      exact prev d hd size h v
    · have one : d = 1 := by omega
      have sub : Subsingleton (ZMod d) := by rw [one];infer_instance
      exact ⟨0,Subsingleton.elim _ _⟩
  obtain ⟨k,hk⟩ := cover
  refine ⟨k,step_solution _ _ ?_⟩
  change φ ((u:ZMod M)-g^k) = 0
  rw [map_sub,map_pow,hk,sub_self]

theorem permute (F : ZMod M → ℚ) (δ z a : ZMod M) (ha : IsUnit a) :
    ∑ c, F (a*(z+c*δ)) = ∑ c, F (a*z+c*δ) := by
  refine Fintype.sum_bijective _ ha.unit.mulLeft_bijective _ _ ?_
  intro c
  simp only [IsUnit.unit_spec]
  ring_nf

theorem cancel (prev : Earlier g) (pos : 0 < D) (eq : g^D = 1)
    (u : (ZMod M)ˣ) (δ z : ZMod M) (nz : δ ≠ 0) :
    ∑ c, color g u (z+c*δ) = 0 := by
  obtain ⟨k,t,tk⟩ := match_unit prev u δ nz
  have h : member g (g^k) := ⟨k,rfl⟩
  have same (a : ZMod M) : flag g a = flag g (g^k*a) := by
    rw [mul_comm (g^k)]
    unfold flag
    by_cases m : member g a
    · rw [ite_eq_left ((reversible pos eq h a).mpr m),ite_eq_left m]
    · rw [ite_eq_right (mt (reversible pos eq h a).mp m),ite_eq_right m]
  simp only [color,sum_sub_distrib,sub_eq_zero]
  calc
    _ = ∑ c, flag g (g^k*(z+c*δ)) := sum_congr rfl fun c _ => same _
    _ = ∑ c, flag g (g^k*z+c*δ) := permute _ _ _ _ (invertible pos eq h)
    _ = ∑ c, flag g (u*z+c*δ) := by
      rw [← Equiv.sum_comp (Equiv.addRight (t*z)) (fun c => flag g (g^k*z+c*δ))]
      refine sum_congr rfl fun c _ => ?_
      change flag g (g^k*z+(c+t*z)*δ) = _
      apply congrArg (flag g)
      linear_combination -z*tk
    _ = _ := (permute _ _ _ _ u.isUnit).symm

end BitRace.ShortSeeds.Fiber
