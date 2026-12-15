import tools.e3.IntervalSieve

/-! 不依赖素数定理的密度下界。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

theorem cover (hl : 1 ≤ l) (h : ∀ q ∈ S, Nat.Prime q ∧ q < 2^l) :
    1 ≤ 2^(11*(l-1).size)*density S := by
  induction l using Nat.strong_induction_on generalizing S with
  | ind l ih =>
    by_cases low : l=1
    · have eq : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro q hq
        obtain ⟨p,lt⟩ := h q hq
        rw [low,pow_one] at lt
        exact lt.not_ge p.two_le)
      simp [eq,density,low]
    let m := (l+1)/2
    let A := S.filter (fun q => q < 2^m)
    have sub : A ⊆ S := filter_subset _ _
    have ha : ∀ q ∈ A, Nat.Prime q ∧ q < 2^m := fun q a =>
      ⟨(h q (sub a)).1,(mem_filter.mp a).2⟩
    have hb : Band (S \ A) (2^l) := by
      intro q b
      obtain ⟨hq,no⟩ := mem_sdiff.mp b
      have le : 2^m ≤ q := le_of_not_gt fun lt => no (mem_filter.mpr ⟨hq,lt⟩)
      refine ⟨(h q hq).1,(h q hq).2,?_⟩
      have := Nat.pow_le_pow_left le 2
      rw [← pow_mul] at this
      exact (Nat.pow_le_pow_right (by decide) (by unfold m;omega)).trans this
    have prev := ih m (by unfold m;omega) (by unfold m;omega) ha
    have next := loss_ge.trans (loss_bound hb (one_lt_pow₀ (by decide) (by omega)))
    have size : (m-1).size < (l-1).size := by
      have hp := Nat.size_pos.mpr (by omega : 0 < l-1)
      have z := Nat.lt_size_self (l-1)
      rw [show (l-1).size = (l-1).size-1+1 by omega,pow_succ] at z
      have := Nat.size_le.mpr (show m-1 < 2^((l-1).size-1) by unfold m;omega)
      omega
    have mul := one_le_mul_of_one_le_of_one_le prev next
    rw [mul_mul_mul_comm,← pow_add,
      show density A * density (S \ A) = density S from by
        unfold density
        rw [← prod_union (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),
          union_sdiff_of_subset sub]] at mul
    exact mul.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (density_pos (fun q a => (h q a).1)).le)

/-- 即使之后要删除大素数倍数，段筛仍给出一半的主项。 -/
theorem lower (hl : 1 ≤ l) (h : ∀ q ∈ S, Nat.Prime q ∧ q < 2^l)
    (room : 2^(budget l+l) ≤ L) :
    (L:ℝ) ≤ 2^(11*(l-1).size+1)*((keep y L S 1).card : ℝ) := by
  have k := precise (y:=y) (L:=L) hl h 1 1 (by decide) (fun _ _ => Nat.coprime_one_right _)
    (by simpa only [one_mul,mul_one] using room)
  rw [pow_one,err,total,Nat.cast_one,one_mul] at k
  have z := mul_le_mul_of_nonneg_left (cover hl h) (Nat.cast_nonneg L)
  have m := mul_le_mul_of_nonneg_left (show (L:ℝ)*density S ≤
      2*((keep y L S 1).card:ℝ) by linarith [(abs_sub_le_iff.mp (show
      |((keep y L S 1).card:ℝ) - L*density S| ≤ L*density S/2 by linarith)).2])
    (show 0 ≤ (2:ℝ)^(11*(l-1).size) by positivity)
  rw [pow_succ]
  linarith only [z,m]

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval
