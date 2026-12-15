import Conjectures.PrimeCertificates.UniformPairResearch.SingleCriterion
import Conjectures.PrimeCertificates.UniformPairResearch.SparseRow
import Conjectures.PrimeCertificates.UniformPairResearch.ReducedAlgorithm

namespace UniformPair.Single

open Finset

variable {n r : ℕ}

/-- 检查开闭区间，避免选模后重复试除。 -/
def trial (n lo hi : ℕ) := scan (fun m => decide (¬m ∣ n)) (hi-lo) (lo+1)

theorem trial_spec (lo hi : ℕ) :
    trial n lo hi = true ↔ ∀ m, lo < m → m ≤ hi → ¬m ∣ n := by
  simp only [trial,scan_spec,decide_eq_true_eq]
  exact ⟨fun h m hl hu => h m hl (by omega), fun h m hl hu => h m hl (by omega)⟩

def noPower (n : ℕ) := scan (fun e => !hit n e n.size 0 (n+1)) (n.size-1) 2

theorem noPower_spec (hn : 2 ≤ n) : noPower n = true ↔ NotPower n := by
  have root (e : ℕ) (le : 2 ≤ e) :
      (!hit n e n.size 0 (n+1)) = true ↔ (Nat.nthRoot e n)^e ≠ n := by
    have h0 : 0 < e := by omega
    rw [hit_eq (by rw [zero_pow h0.ne']; omega) _ (by omega)]
    change (!rootTest n e) = true ↔ _
    simp [← rootTest_spec h0]
  rw [noPower,scan_spec]
  constructor
  · intro h e he
    obtain ⟨lo,hi⟩ := mem_Icc.mp he
    exact (root e lo).mp (h e lo (by omega))
  · intro h e lo hi
    exact (root e lo).mpr (h e (mem_Icc.mpr ⟨lo,by omega⟩))

def rowTest (n r : ℕ) := scan (check n r) (n.size*r.sqrt-1) 1

theorem rowTest_spec (hn : 2 ≤ n) (hr : 1 < r) : rowTest n r = true ↔ Rows n r := by
  rw [rowTest,scan_spec]
  exact ⟨fun h a lo hi => (check_spec hn hr a).mp (h a lo (by omega)),
    fun h a lo hi => (check_spec hn hr a).mpr (h a lo (by omega))⟩

/-- 小输入用试除收尾，大输入只补查到选中的模数。选模结果在各检查间共享。 -/
def run (n cutoff : ℕ) : Bool :=
  if n < 2 then false
  else
    let lo := min n.sqrt (max 1 cutoff)
    if trial n 1 lo then
      if n.sqrt ≤ lo then true
      else
        let r := select n
        if trial n lo (min n.sqrt r) then
          if n.sqrt ≤ r then true else noPower n && rowTest n r
        else false
    else false

theorem run_spec (n cutoff : ℕ) : run n cutoff = true ↔ n.Prime := by
  unfold run
  by_cases small : n < 2
  · rw [ite_eq_left small]
    exact iff_of_false (by decide) (fun hp => small.not_ge hp.two_le)
  rw [ite_eq_right small]
  have hn : 2 ≤ n := by omega
  let lo := min n.sqrt (max 1 cutoff)
  have l : 1 ≤ lo := le_min (Nat.le_sqrt.mpr (by omega)) (le_max_left _ _)
  have u : lo ≤ n.sqrt := min_le_left _ _
  have hr := select_gt_one hn
  have primeTrial (hp : n.Prime) (m : ℕ) (le : 2 ≤ m) (lt : m ≤ n.sqrt) : ¬m ∣ n :=
    (Nat.prime_def_le_sqrt.mp hp).2 m le lt
  dsimp only
  split
  · rename_i first
    have a := (trial_spec 1 lo).mp first
    split
    · rename_i done
      have d : n.sqrt ≤ lo := done
      exact iff_of_true rfl (Nat.prime_def_le_sqrt.mpr ⟨hn,fun m hm hu => a m hm (hu.trans d)⟩)
    · split
      · rename_i second
        have b := (trial_spec lo (min n.sqrt (select n))).mp second
        have all (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ n.sqrt) (hr' : m ≤ select n) : ¬m ∣ n := by
          rcases le_or_gt m lo with h|h
          · exact a m hm h
          · exact b m h (le_min hu hr')
        split
        · rename_i done
          exact iff_of_true rfl (Nat.prime_def_le_sqrt.mpr
            ⟨hn,fun m hm hu => all m hm hu (hu.trans done)⟩)
        · rename_i large
          rw [Bool.and_eq_true,noPower_spec hn,rowTest_spec hn hr,← test_iff]
          exact ⟨fun h => ⟨hn,fun m hm hu hd => (all m hm (by omega) hu hd).elim,h⟩,
            fun h => h.2.2⟩
      · rename_i miss
        exact iff_of_false (by decide) (fun hp => miss ((trial_spec lo _).mpr
          (fun m hm hu => primeTrial hp m (by omega) (le_min_iff.mp hu).1)))
  · rename_i miss
    exact iff_of_false (by decide) (fun hp => miss ((trial_spec 1 lo).mpr
      (fun m hm hu => primeTrial hp m hm (hu.trans u))))

/-- 保留上一版能靠试除完成的输入范围。其余输入先筛至位数平方。 -/
def isPrime (n : ℕ) := run n (if n.sqrt ≤ Reduced.radius n.size then n.sqrt else n.size^2)

theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := run_spec n _

theorem agrees (n : ℕ) : isPrime n = Reduced.isPrime n := by
  apply Bool.eq_iff_iff.mpr
  rw [isPrime_spec, Reduced.isPrime_spec]

theorem agrees_original (n : ℕ) : isPrime n = screening n :=
  (agrees n).trans (Reduced.agrees n)

end UniformPair.Single
