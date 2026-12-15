import BitRace.Replay.MeanPrice

/-! The actual fixed prefix imposes stronger necessary conditions on
generator paths than a calculation which assigns the prefix zero time. -/
namespace BitRace.Dispatch.Job

open Replay Finset ShortOrder.Prefix.Reuse EF.Criterion EF.Criterion.MulDigit
open EF.Criterion.Mont EF.Criterion.Sweep

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

/-- A quantitative escape condition. The mass is a fraction of *all*
words, not a conditional fraction of the already accepted words. -/
theorem strict_escape (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (good : J.Covers) (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ D : Finset Bits, (1/3 + tax K)*(p.size:ℚ) + 35/2 < p.size*D.sum weight ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧
        J.steps p z < p.size*(p.size-2) ∧
        ¬ FullSteps p (ShortOrder.Prefix.Reuse.raw K p z) (J.steps p z) := by
  classical
  let t := (J.core hk hm).tree p
  let cheap (z : Bits) := J.charged p z < p.size*(p.size-2)
  let A := t.leaves.filter cheap
  let E := t.leaves.filter fun z => ¬ cheap z
  let D := A.filter (high K p)
  let L := A.filter fun z => ¬ high K p z
  have len (z) (hz : z ∈ A) := ((J.core hk hm).leaf p z).mp (mem_filter.mp hz).1
  have h₁ : D.sum weight + L.sum weight = A.sum weight := sum_filter_add_sum_filter_not _ _ _
  have h₂ : A.sum weight + E.sum weight = 1 :=
    (sum_filter_add_sum_filter_not _ _ _).trans t.mass_one
  have low := rare_low (D := L) (K := K) hp (by omega)
    (fun z hz => len z (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have price := J.expensive_after hk hm hp big gen E (filter_subset _ _)
    (fun z hz => le_of_not_gt (mem_filter.mp hz).2)
  refine ⟨D,?_,?_⟩
  · rw [← h₁] at h₂
    have s := congrArg (fun q : ℚ => (p.size:ℚ)*q) h₂
    linarith only [low,price,s]
  · intro z hz
    obtain ⟨mem,hi⟩ := mem_filter.mp hz
    have hit := high_reaches hp (by omega) big (len z mem) hi
    have fast : J.steps p z < p.size*(p.size-2) := by
      have h := (mem_filter.mp mem).2
      unfold cheap charged at h
      rwa [hit.2.2.2,ite_eq_right (by decide : ¬ false = true)] at h
    refine ⟨hit,hi,good p z hp hit hi,fast,?_⟩
    intro paid
    have large : 5 ≤ p := by
      by_contra! tiny
      have : p.size ≤ 3 := Nat.size_le.mpr (by omega)
      omega
    exact fast.not_ge (paid.floor large)

/-- Expected continuation work over the whole tree. A late rejection
is charged as well. -/
theorem mean_bound (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∑ z ∈ ((J.core hk hm).tree p).leaves, weight z * J.charged p z <
        (2/3-tax K)*(p.size:ℚ)^2-20*p.size := by
  have up : 3*(CM.U p.size:ℚ) ≤ 2*(p.size:ℚ)^2 + 24*p.size := by
    exact_mod_cast CM.U_upper p.size
  linarith only [J.spent_after hk hm hp big gen,tax_lower hk (hm.trans big),up]

/-- Signed saving, not just a count of fast paths. Work above the
reference value on another high-order word counts against the savings. -/
theorem signed_saving (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ H : Finset Bits,
      (∀ z, z ∈ H ↔ z.length = WordScan.width p.size ∧ high K p z) ∧
      (1/3+tax K)*(p.size:ℚ)^2 + 35/2*p.size + 1 <
        ∑ z ∈ H, weight z * ((p.size:ℚ)*(p.size-2)-J.steps p z) := by
  classical
  let t := (J.core hk hm).tree p
  let H := t.leaves.filter (high K p)
  let L := t.leaves.filter fun z => ¬high K p z
  have len (z : Bits) : z ∈ t.leaves ↔ z.length = WordScan.width p.size :=
    (J.core hk hm).leaf p z
  have add : H.sum weight + L.sum weight = 1 :=
    (sum_filter_add_sum_filter_not _ _ _).trans t.mass_one
  have low := rare_low (D := L) (K := K) hp (by omega)
    (fun z hz => (len z).mp (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have work : ∑ z ∈ H, weight z * J.steps p z < (2/3-tax K)*(p.size:ℚ)^2-20*p.size := by
    refine lt_of_le_of_lt ?_ (J.mean_bound hk hm hp big gen)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (show H ⊆ t.leaves from
      filter_subset _ _) (fun z _ _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)))
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨mem,hi⟩ := mem_filter.mp hz
    have hit := high_reaches hp (by omega) big ((len z).mp mem) hi
    simp only [charged,hit.2.2.2,Bool.false_eq_true,ite_false,le_refl]
  refine ⟨H,fun z => by rw [show H = t.leaves.filter (high K p) from rfl,mem_filter,len],?_⟩
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have sz : 2 < (p.size:ℚ) := by exact_mod_cast (show 2 < p.size by omega)
  have small := mul_lt_mul_of_pos_right low (sub_pos.mpr sz)
  have sum := congrArg (fun q : ℚ => q * ((p.size:ℚ)*(p.size-2))) add
  linarith only [work,small,sum]

end BitRace.Dispatch.Job
