import CubicTypical
import CubicBatch

/-! 按其他行条件化。共同素因子从大到小均可用同一个截断。 -/
namespace BitRace.Triad
open Finset

theorem crossDivisor (s : Finset ℕ) (Y : ℕ) (hy : 1 ≤ Y)
    (small : ∀ p ∈ s, p ≤ Y) (big : Y < ∏ p ∈ s, p) :
    ∃ u ⊆ s, Y < ∏ p ∈ u, p ∧ (∏ p ∈ u, p) ≤ Y^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at big; omega
  | @insert a s ha ih =>
    by_cases h : Y < ∏ p ∈ s, p
    · obtain ⟨u,hu,hg⟩ := ih (fun p hp => small p (mem_insert_of_mem hp)) h
      exact ⟨u,hu.trans (subset_insert a s),hg⟩
    refine ⟨insert a s,Subset.rfl,big,?_⟩
    rw [prod_insert ha,sq]
    exact Nat.mul_le_mul (small _ (mem_insert_self _ _)) (le_of_not_gt h)

theorem weightedTail {A : Type*} [DecidableEq A] (s : Finset A)
    (mass : Finset A → ℝ) (w : A → ℝ) (c : ℝ)
    (bound : ∀ u ∈ s.powerset, c*mass u ≤ ∏ i ∈ u, w i) :
    c * (∑ u ∈ s.powerset, mass u) ≤ ∏ i ∈ s, (1+w i) := by
  rw [mul_sum]
  refine (sum_le_sum bound).trans_eq ?_
  rw [Finset.prod_one_add]

theorem freeBelow (S : Finset ℕ) (m : ℕ)
    (large : m < ∏ p ∈ S, p) (pos : 0 < m)
    (cop : Set.Pairwise (↑S : Set ℕ) Nat.Coprime) :
    ∃ p ∈ S, ¬p ∣ m := by
  by_contra! all
  apply (Nat.not_le.mpr large)
  apply Nat.le_of_dvd pos
  clear large
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · have aux (t : Finset ℕ) (h : ∀ p ∈ t, a.Coprime p) : a.Coprime (∏ p ∈ t, p) := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert p u hu step =>
          rw [prod_insert hu]
          exact (h p (mem_insert_self p u)).mul_right
            (step (fun q hq => h q (mem_insert_of_mem hq)))
      exact aux s (fun p hp => cop (mem_insert_self a s) (mem_insert_of_mem hp)
        (by intro e; subst p; contradiction))
    · exact all _ (mem_insert_self _ _)
    · exact ih (cop.mono (show (↑s : Set ℕ) ⊆ ↑(insert a s) from subset_insert a s))
        (fun p hp => all _ (mem_insert_of_mem hp))

theorem retryBarrier {T q U : ℚ} (step : 1 ≤ T)
    (rare : U*q ≤ 1) : ¬ T < U*q := by linarith

theorem twoTails {a b : ℚ} (ha : a < 1/128) (hb : b < 1/128) :
    a+b < 1/64 := by linarith

end BitRace.Triad
