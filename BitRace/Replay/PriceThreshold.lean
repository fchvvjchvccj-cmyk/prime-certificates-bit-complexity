import BitRace.Replay.StrictMass

/-! Parameterized necessary conditions for a full or compressed
representation. They concern measured continuation costs. -/
namespace BitRace.Dispatch.Job
open Replay Finset ShortOrder.Prefix.Reuse EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

/-- An arbitrary positive price threshold, with a rational inequality
cleared of denominators involving the word length. -/
theorem price_cap (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (good : J.Covers) (gen : ((J.core hk hm).tree p).Pays p.size)
    {T : ℚ} (pos : 0 < T) :
    ∃ D : Finset Bits,
      T*((p.size:ℚ)-1/2-p.size*D.sum weight) <
        p.size*((2/3-tax K)*(p.size:ℚ)^2-20*p.size) ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧ (J.steps p z:ℚ) < T := by
  classical
  let t := (J.core hk hm).tree p
  let A := t.leaves.filter fun z => (J.charged p z:ℚ) < T
  let E := t.leaves.filter fun z => ¬ (J.charged p z:ℚ) < T
  let D := A.filter (high K p)
  let L := A.filter fun z => ¬ high K p z
  have len (z) (hz : z ∈ A) := ((J.core hk hm).leaf p z).mp (mem_filter.mp hz).1
  have h₁ : D.sum weight + L.sum weight = A.sum weight := sum_filter_add_sum_filter_not _ _ _
  have h₂ : A.sum weight + E.sum weight = 1 :=
    (sum_filter_add_sum_filter_not _ _ _).trans t.mass_one
  have low := rare_low (D := L) (K := K) hp (by omega)
    (fun z hz => len z (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have heavy : T*E.sum weight < (2/3-tax K)*(p.size:ℚ)^2-20*p.size := by
    refine lt_of_le_of_lt ?_ (J.mean_bound hk hm hp big gen)
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show E ⊆ t.leaves from filter_subset _ _)
      (fun z _ _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)))
    apply Finset.sum_le_sum
    intro z hz
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt (mem_filter.mp hz).2) (EF.weight_pos z).le
  refine ⟨D,?_,?_⟩
  · rw [← h₁] at h₂
    have ps : 0 < (p.size:ℚ) := by exact_mod_cast (by omega : 0 < p.size)
    have bound : (p.size:ℚ) - 1/2 - p.size*D.sum weight < p.size*E.sum weight := by
      linarith only [low,congrArg (fun q : ℚ => (p.size:ℚ)*q) h₂]
    exact (mul_lt_mul_of_pos_left bound pos).trans
      (by rw [mul_left_comm];exact mul_lt_mul_of_pos_left heavy ps)
  · intro z hz
    obtain ⟨mem,hi⟩ := mem_filter.mp hz
    have hit := high_reaches hp (by omega) big (len z mem) hi
    have fast := (mem_filter.mp mem).2
    rw [charged,ite_eq_right (by simp [hit.2.2.2])] at fast
    exact ⟨hit,hi,good p z hp hit hi,fast⟩

/-- Even an average of four thirds of the original width in total
transfers per doubling must be avoided on a positive fraction of words. -/
theorem compressed_escape (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (good : J.Covers) (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ D : Finset Bits, 3/2*tax K*(p.size:ℚ)+55/2 < p.size*D.sum weight ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧
        3*J.steps p z < 2*p.size*(p.size-2) := by
  have sz : 2 < (p.size:ℚ) := by exact_mod_cast (by omega : 2 < p.size)
  have ps : 0 < (p.size:ℚ) := by linarith
  obtain ⟨D,h,fast⟩ := J.price_cap hk hm hp big good gen
    (T := 2/3*(p.size:ℚ)*(p.size-2)) (by have := sub_pos.mpr sz;positivity)
  refine ⟨D,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (p.size:ℚ))
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr sz.le)
    have tn : 0 ≤ tax K := by unfold tax;positivity
    have hq := mul_nonneg tn (sq_nonneg (p.size:ℚ))
    linarith only [h,ps,hq]
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := fast z hz
    refine ⟨h₁,h₂,h₃,?_⟩
    have frac : 3*(J.steps p z:ℚ) < 2*p.size*((p.size:ℚ)-2) := by linarith
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_sub (by omega : 2 ≤ p.size)] at frac
    exact_mod_cast frac

end BitRace.Dispatch.Job
