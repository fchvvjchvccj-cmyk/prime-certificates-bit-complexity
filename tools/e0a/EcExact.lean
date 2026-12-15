import EcEnd

namespace BitRace.Ec

/-- c 是由已认证的终端素支撑组成的乘子。 -/
theorem support {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a c m : R) (hn : m≠0) (hc : c≠0)
    (tail : ∀ p : R, Prime p → p ∣ c → p ∣ m)
    (h : ∀ u : R, a ∣ c*u ↔ m ∣ u) :
    Associated a (c*m) := by
  obtain ⟨v,hv⟩ := (h m).mpr (dvd_refl _)
  by_cases u : IsUnit v
  · rw [hv]
    exact associated_mul_unit_right _ _ u
  obtain ⟨p,hi,d⟩ := WfDvdMonoid.exists_irreducible_factor u (show v≠0 from by
    intro z
    rw [z,mul_zero] at hv
    exact mul_ne_zero hc hn hv)
  have hp := hi.prime
  have pm : p ∣ m := by
    rcases hp.dvd_or_dvd (show p ∣ c*m from by rw [hv]; exact dvd_mul_of_dvd_right d a) with l|l
    · exact tail p hp l
    · exact l
  obtain ⟨w,hw⟩ := pm
  obtain ⟨j,hj⟩ := d
  have f : a ∣ c*w := by
    refine ⟨j, mul_left_cancel₀ hp.ne_zero ?_⟩
    rw [hw,hj] at hv
    linear_combination hv
  obtain ⟨s,hs⟩ := (h w).mp f
  exfalso
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  refine ⟨s, mul_left_cancel₀ hn ?_⟩
  calc
    _ = m := by ring
    _ = p*w := hw
    _ = _ := by rw [hs]; ring

theorem contract {R : Type*} [CommRing R] [IsDomain R]
    (c m u : R) (h : c≠0) : c*m ∣ c*u ↔ m ∣ u :=
  mul_dvd_mul_iff_left h

end BitRace.Ec
