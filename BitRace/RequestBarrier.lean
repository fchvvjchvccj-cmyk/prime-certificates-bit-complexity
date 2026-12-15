import BitRace.Replay.ExpensiveMass
import BitRace.Replay.ReuseCompare

/-! A winning prime length forces a quantitative set of high-order
words for which full-width read/write of every doubling is impossible. -/
namespace BitRace.ShortOrder.Prefix.Reuse

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open BitRace.Dispatch Finset

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

/-- Even generous selection of the report and independent base for
each request cannot avoid the depth bound when the implementation
actually pays for these steps. -/
def FullSteps (n a t : ℕ) : Prop :=
  ∃ auth l m, let r := test auth n a l
    r.yes = true ∧ Depth r m ∧ 2*m*n.size ≤ t

def raw (K n : ℕ) (z : Bits) :=
  Marked.MontGuard.decode n ((2^K)^Marked.MontGuard.limbs n.size K) (Marked.base z)

theorem FullSteps.floor {n a t : ℕ} (hn : 5 ≤ n) (h : FullSteps n a t) :
    n.size*(n.size-2) ≤ t := by
  obtain ⟨_,_,_,yes,depth,pay⟩ := h
  have big := (large_request hn yes).depth depth
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (by omega)).trans pay

theorem on_path {z : Bits} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hit : reached K M p z) :
    J.steps p z ≤ ((J.core hk hm).tree p).cost z ∧
    J.steps p z ≤ (J.core hk hm).work p z := by
  obtain ⟨big,ho,len,passed⟩ := hit
  rw [((J.core hk hm).clocks p z len).2]
  have h : (J.core hk hm).work p z = 6*p.size+3+(Job.preCost K p z+J.steps p z) := by
    change J.work p z = _
    rw [Job.work,ite_eq_right (not_lt.mpr big),ite_eq_left ho,Job.charged,ite_eq_right (by simp [passed])]
  omega

theorem verifier_excludes {C : ℕ} {z : Bits} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hit : reached K M p z) (hc : C ≤ p.size) (e2 : (J.core hk hm).Deadline p C) :
    ¬ FullSteps p (raw K p z) (J.steps p z) := by
  intro h
  obtain ⟨_,_,_,yes,depth,pay⟩ := h
  have big := hit.1
  have hb : 65 ≤ p.size := by omega
  have low : 5 ≤ p := by
    by_contra! tiny
    have : p.size ≤ 3 := Nat.size_le.mpr (by omega)
    omega
  have slow := (two_passes hb hc (large_request low yes) depth pay).1
  have up := e2 z hit.2.2.1
  have := (on_path J hk hm hit).2
  omega

/-- Every large prime has a word to which the verifier exclusion applies.
In particular the guard cannot hide all the costly paths. -/
theorem avoid_one {C : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (good : J.Covers) (hc : C ≤ p.size)
    (e2 : (J.core hk hm).Deadline p C) :
    ∃ z, reached K M p z ∧ J.yes p z = true ∧ ¬ FullSteps p (raw K p z) (J.steps p z) := by
  obtain ⟨z,len,hi⟩ := word_exists K hp (by omega)
  have hit := high_reaches hp (by omega) big len hi
  exact ⟨z,hit,good p z hp hit hi,verifier_excludes J hk hm hit hc e2⟩

/-- F alone forces a nonnegligible share of successful, high-order
words to avoid the indicated traffic. It does not suffice to improve
a handful of favorable bases while doing full sweeps on the rest. -/
theorem escape (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (good : J.Covers)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    ∃ D : Finset Bits, (p.size : ℚ)-33 < 3*p.size*(D.sum weight) ∧
      ∀ z ∈ D, reached K M p z ∧ high K p z ∧ J.yes p z = true ∧
        ¬ FullSteps p (raw K p z) (J.steps p z) := by
  classical
  let t := (J.core hk hm).tree p
  let A := t.leaves.filter fun z => t.cost z < p.size*(p.size-2)
  let D := A.filter (high K p)
  let L := A.filter fun z => ¬ high K p z
  have len (z) (hz : z ∈ A) := ((J.core hk hm).leaf p z).mp (mem_filter.mp hz).1
  have sum : D.sum weight + L.sum weight = A.sum weight := sum_filter_add_sum_filter_not _ _ _
  have low := rare_low (D := L) (K := K) hp (by omega)
    (fun z hz => len z (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have cheap : (p.size : ℚ)-30 < 3*p.size*(A.sum weight) := cheap_mass (by omega) gen
  refine ⟨D,?_,?_⟩
  · rw [← sum] at cheap
    linarith only [low,cheap]
  · intro z hz
    obtain ⟨mem,hi⟩ := mem_filter.mp hz
    have hit := high_reaches hp (by omega) big (len z mem) hi
    refine ⟨hit,hi,good p z hp hit hi,?_⟩
    intro paid
    have large : 5 ≤ p := by
      by_contra! tiny
      have : p.size ≤ 3 := Nat.size_le.mpr (by omega)
      omega
    exact (mem_filter.mp mem).2.not_ge ((paid.floor large).trans (on_path J hk hm hit).1)

end BitRace.ShortOrder.Prefix.Reuse
