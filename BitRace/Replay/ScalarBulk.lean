import BitRace.Replay.ScalarHit

/-! The same marked seed can be used for every allowed local
modulus, including all alignment tests. -/
namespace BitRace.PowerClass.Scalar
open Finset Polynomial
open scoped Classical

def Ready (n t : ℕ) :=
  ∀ h : ℕ, 1 < h → n.Coprime h → h ≤ threshold n ^ 2 → ∃ c, Accept n h t c

def moduli (p : ℕ) :=
  (Icc 1 (threshold p^2)).filter (fun h => 1 < h ∧ p.Coprime h)

noncomputable def allBad (K : Type) [Field K] (p : ℕ) :=
  (moduli p).biUnion (fun h => bad K p h)

variable {p h t : ℕ} {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]

theorem size_bound :
    (allBad K p).card ≤ (threshold p)^8 := by
  have card : (moduli p).card ≤ threshold p^2 := by
    unfold moduli
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have one (m) (hm : m ∈ moduli p) : (bad K p m).card ≤ (threshold p ^ 2)^3 := by
    obtain ⟨mem,hi,cop⟩ := mem_filter.mp hm
    obtain ⟨z,hz⟩ := exists_root (K := K) cop
    exact (bound hi cop hz).trans (Nat.pow_le_pow_left (mem_Icc.mp mem).2 _)
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ one).trans ?_)
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ card).trans_eq (by ring)

theorem ready (good : (t:K) ∉ allBad K p) : Ready p t := by
  intro m pos cop lim
  have escape : (t:K) ∉ bad K p m := by
    intro hit
    have mem : m ∈ moduli p := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,lim⟩,pos,cop⟩
    exact good (mem_biUnion.mpr ⟨m,mem,hit⟩)
  obtain ⟨z,hz⟩ := exists_root (K := K) cop
  obtain ⟨c,_,_,cert⟩ := certify pos cop hz escape
  exact ⟨c,cert⟩

end BitRace.PowerClass.Scalar
