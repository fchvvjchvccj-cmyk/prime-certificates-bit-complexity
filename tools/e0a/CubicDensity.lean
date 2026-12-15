import CubicShared

/-! 将支撑的有限计数、异常集和完整剩余类证书相连。 -/
namespace BitRace.Triad
open Finset

theorem fewSmall {A : Type*} [DecidableEq A] (labels : Finset A)
    (support : A → Finset ℕ) (words : Finset ℕ) (rows : Finset ℕ → Finset ℕ)
    (inside : words ⊆ (labels.image support).biUnion rows)
    (bound : ∀ u ∈ labels.image support, (rows u).card ≤ 162*4^u.card) :
    words.card ≤ 162*(∑ u ∈ labels.image support, 4^u.card) := by
  have h := (card_le_card inside).trans card_biUnion_le
  rw [mul_sum]
  exact h.trans (sum_le_sum bound)

theorem exceptionCount {A I : Type*} [DecidableEq A] (s : Finset I) (bad : I → Finset A)
    (accept : Finset A) (cost : A → ℕ) (L U T : ℕ)
    (budget : ∀ a ∈ accept, cost a ≤ U)
    (heavy : ∀ a ∈ accept, (∀ i ∈ s, a ∉ bad i) → L ≤ cost a)
    (expensive : U < L)
    (rare : ∀ i ∈ s, (bad i).card ≤ T) : accept.card ≤ s.card*T := by
  have inc : accept ⊆ s.biUnion bad := by
    intro a ha
    by_contra h
    have none : ∀ i ∈ s, a ∉ bad i := fun i hi hin => h (mem_biUnion.mpr ⟨i,hi,hin⟩)
    exact (Nat.not_le.mpr expensive) ((heavy a ha none).trans (budget a ha))
  have h := (card_le_card inc).trans card_biUnion_le
  simpa using h.trans (sum_le_sum rare)

theorem robustCover {I J : Type*} (rows : Finset I) (pr : I → Finset ℕ)
    (index : Finset J) (boxes : J → Finset ℕ) (modulus : J → ℕ)
    (C : Finset ℕ) (X R : ℕ) (rp : 0 < R)
    (cop : ∀ i ∈ rows, Set.Pairwise (↑(pr i) : Set ℕ) Nat.Coprime)
    (large : ∀ i ∈ rows, R ≤ ∏ p ∈ pr i, p)
    (valid : ∀ j ∈ index, (boxes j).card ≤ 1 ∨
      (0 < modulus j ∧ ∃ i ∈ rows, ∀ p ∈ pr i, p ∣ modulus j))
    (lim : ∀ j ∈ index, ∀ x ∈ boxes j, x ≤ X)
    (same : ∀ j ∈ index, ∀ x ∈ boxes j, ∀ y ∈ boxes j, x ≡ y [MOD modulus j])
    (inside : C ⊆ index.biUnion boxes) :
    C.card ≤ index.card*(X/R+1) := by
  apply coverCost index C boxes inside
  intro j hj
  rcases valid j hj with one | ⟨pos,i,hi,all⟩
  · exact one.trans (Nat.succ_le_succ (Nat.zero_le _))
  apply progressionSize _ _ _ (modulus j) rp _ (lim j hj) (same j hj)
  by_contra! lt
  obtain ⟨p,hp,miss⟩ := freeBelow _ _ (lt_of_lt_of_le lt (large i hi)) pos (cop i hi)
  exact miss (all p hp)

end BitRace.Triad
