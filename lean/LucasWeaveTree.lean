import LucasWeaveBound

/-! 对真实有限纤维上的自适应判零树计费。只沿默认分支合计次数。 -/
namespace LucasWeave
open Polynomial Finset
open scoped Classical
noncomputable section

inductive Tree (K : Type) [Field K] where
  | leaf (yes : Bool)
  | ask (f : K[X]) (zero nonzero : Tree K)

variable {K : Type} [Field K] [DecidableEq K]

def answer (z : K) : Tree K → Bool
  | .leaf y => y
  | .ask f l r => if f.eval z=0 then answer z l else answer z r

def ordinary : Tree K → Bool
  | .leaf y => y
  | .ask f l r => if f=0 then ordinary l else ordinary r

def charge : Tree K → ℕ
  | .leaf _ => 0
  | .ask f l r => if f=0 then charge l else f.natDegree + charge r

def rare : Tree K → Finset K
  | .leaf _ => ∅
  | .ask f l r => if f=0 then rare l else f.roots.toFinset ∪ rare r

theorem few (t : Tree K) : (rare t).card ≤ charge t := by
  induction t with
  | leaf => simp [rare,charge]
  | ask f l r hl hr =>
    by_cases h : f=0
    · simpa only [rare,charge,ite_eq_left h] using hl
    · simp only [rare,charge,ite_eq_right h]
      exact (card_union_le _ _).trans (Nat.add_le_add
        ((Multiset.toFinset_card_le _).trans (card_roots' f)) hr)

theorem typical (t : Tree K) (z : K) (hz : z ∉ rare t) :
    answer z t = ordinary t := by
  induction t with
  | leaf => rfl
  | ask f l r hl hr =>
    by_cases h : f=0
    · simp only [rare,ite_eq_left h] at hz
      simp [h,answer,ordinary,hl hz]
    · simp only [rare,ite_eq_right h,mem_union,not_or,Multiset.mem_toFinset,mem_roots h,
        IsRoot.def] at hz
      simp only [answer,ordinary,ite_eq_right h,ite_eq_right hz.1,hr hz.2]

theorem rejectGeneric (t : Tree K) (bad : Finset K) (big : charge t < bad.card)
    (safe : ∀ z ∈ bad, answer z t = false) : ordinary t = false := by
  obtain ⟨z,hz,u⟩ := not_subset.mp (show ¬ bad ⊆ rare t from
    fun e => (not_le.mpr big) ((card_le_card e).trans (few t)))
  exact (typical t z u).symm.trans (safe z hz)

theorem fiber {I : Type} (codes : Finset I) (t : I → Tree K)
    (good bad : Finset K)
    (cover : ∀ z ∈ good, ∃ w ∈ codes, answer z (t w) = true)
    (safe : ∀ w ∈ codes, ∀ z ∈ bad, answer z (t w) = false)
    (cap : ∀ w ∈ codes, charge (t w) < bad.card) :
    good.card ≤ ∑ w ∈ codes, charge (t w) := by
  have u : good ⊆ codes.biUnion (fun w => rare (t w)) := by
    intro z hz
    obtain ⟨w,hw,yes⟩ := cover z hz
    refine mem_biUnion.mpr ⟨w,hw,?_⟩
    by_contra h
    rw [typical _ _ h,rejectGeneric _ _ (cap w hw) (safe w hw)] at yes
    contradiction
  exact (card_le_card u).trans (card_biUnion_le.trans (sum_le_sum fun i _ => few (t i)))

end
end LucasWeave
