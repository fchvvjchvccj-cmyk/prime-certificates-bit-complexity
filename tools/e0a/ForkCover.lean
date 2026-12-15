import ForkVisible

/-! 两支覆盖与任意有限个独立坐标的覆盖。这里不假定稳定子群正规。 -/
namespace BitRace.ForkGate

theorem twoCover {G : Type*} [Group G] (H U V : Subgroup G)
    (all : ∀ x ∈ H, x ∈ U ∨ x ∈ V) (y : G) (hy : y ∈ H) (out : y ∉ V) :
    H ≤ U := by
  have yu := (all _ hy).resolve_right out
  intro x hx
  by_contra bad
  have xv := (all x hx).resolve_left bad
  rcases all (x*y) (H.mul_mem hx hy) with hu|hv
  · exact bad (by simpa using U.mul_mem hu (U.inv_mem yu))
  · exact out (by simpa using V.mul_mem (V.inv_mem xv) hv)

theorem axes {ι G : Type*} [Fintype ι] [CommGroup G] {A : ι → Type*}
    [∀ i, CommGroup (A i)] (f : ∀ i, G →* A i) (H : Subgroup G)
    (all : ∀ x ∈ H, ∃ i, f i x = 1) :
    ∃ i, ∀ x ∈ H, (∀ j, j ≠ i → f j x = 1) → f i x = 1 := by
  classical
  by_contra! bad
  choose x hx rest some using bad
  obtain ⟨i,hi⟩ := all (∏ i, x i) (H.prod_mem (fun i _ => hx i))
  have key : f i (∏ j, x j)=f i (x i) := by
    rw [map_prod]
    exact Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ ne => rest j i (Ne.symm ne))
  exact some i (key.symm.trans hi)

end BitRace.ForkGate
