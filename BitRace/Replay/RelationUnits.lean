import BitRace.Replay.RelationExists

/-! The unit at the terminal forces all used vertices to be units.
Consequently there is no gcd on individual diagram labels. -/
namespace BitRace.Relations
open Finset

variable {n F t : ℕ} {x : Diagram F}

def Rows (n : ℕ) {F : ℕ} (x : Diagram F) := ∀ s,
  x (network F s).a * x (network F s).b ≡ x (network F s).c [MOD n]

theorem zero_mem (F : ℕ) : 0 ∈ pool F.size (request F) := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨F,mem_insert_self _ _,mem_biUnion.mpr
    ⟨F.size,mem_range.mpr (by omega),?_⟩⟩)
  rw [band,Nat.div_eq_of_lt (Nat.lt_size_self _),mem_Icc]
  omega

theorem split_unit (rows : Rows n x) (mem : t ∈ pool F.size (request F)) (le : 3 ≤ t) :
    (x (key F t)).Coprime n ↔
      (x (key F (left t))).Coprime n ∧ (x (key F (right t))).Coprime n := by
  have eq : x (key F (left t))*x (key F (right t)) ≡ x (key F t) [MOD n] :=
    rows (some ⟨t,mem_filter.mpr ⟨mem,le⟩⟩)
  rw [← Nat.coprime_mul_iff_left,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,eq.gcd_eq]

theorem descend (rows : Rows n x) (mem : t ∈ pool F.size (request F)) (le : 3 ≤ t)
    (unit : (x (key F t)).Coprime n) :
    (x (key F 1)).Coprime n ∧ (x (key F 2)).Coprime n := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have h := (split_unit rows mem le).mp unit
    by_cases last : t = 3
    · subst t
      exact h
    obtain ⟨_,_,lt,_⟩ := parts le
    have hr : 3 ≤ right t := by unfold right left;omega
    exact ih (right t) lt (closed (request_size F) mem le).2 hr h.2

theorem propagate (rows : Rows n x) (hF : 3 ≤ F)
    (zero : x (key F 0) = 1) (last : x (key F F) = 1) :
    ∀ i, (x i).Coprime n := by
  have base := descend rows (main_mem F) hF (by rw [last];simp)
  have all (t : ℕ) (mem : t ∈ pool F.size (request F)) : (x (key F t)).Coprime n := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases small : t < 3
      · interval_cases t
        · rw [zero];simp
        · exact base.1
        · exact base.2
      have le := le_of_not_gt small
      obtain ⟨_,lt,hi,_⟩ := parts le
      obtain ⟨a,b⟩ := closed (request_size F) mem le
      exact (split_unit rows mem le).mpr ⟨ih (left t) (lt.trans hi) a,ih (right t) hi b⟩
  intro i
  have h := all i.val i.property
  rwa [show key F i.val = i from Subtype.ext (vertex_val i.property)] at h

/-- One gcd on all final projections. All the other required units
follow from the terminal. The prime factors of F must still be found. -/
def batch (n F : ℕ) (x : Diagram F) : Bool :=
  decide (1 < n ∧ 3 ≤ F ∧ F < n ∧ n < (F+1)^2 ∧ (∀ i, x i < n) ∧
    x (key F 0) = 1 ∧ x (key F F) = 1 ∧
    (∀ s, x (network F s).a * x (network F s).b ≡ x (network F s).c [MOD n]) ∧
    n.Coprime (∏ r ∈ F.primeFactors, (x (key F (F/r))-1)))

theorem expand (ok : batch n F x = true) : verify n F x = true := by
  obtain ⟨hn,le,lt,size,bounds,zero,last,rows,unit⟩ := of_decide_eq_true ok
  have all := propagate (x := x) (n := n) rows le zero last
  refine decide_eq_true ⟨hn,by omega,lt,size,fun i => ⟨bounds i,all i⟩,rows,last,?_⟩
  intro r hr
  have clean := (Nat.coprime_prod_right_iff.mp unit) r hr
  refine ⟨?_,clean⟩
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,Nat.zero_sub,Nat.coprime_zero_right] at clean
  omega

theorem batch_prime (ok : batch n F x = true) : n.Prime := verified (expand ok)

theorem pack (le : 3 ≤ F) (zero : x (key F 0) = 1) (ok : verify n F x = true) :
    batch n F x = true := by
  obtain ⟨hn,_,lt,size,bounds,rows,last,checks⟩ := of_decide_eq_true ok
  exact decide_eq_true ⟨hn,le,lt,size,fun i => (bounds i).1,zero,last,rows,
    Nat.coprime_prod_right_iff.mpr (fun r hr => (checks r hr).2)⟩

theorem batch_witness (hp : n.Prime) {g : ZMod n} (nz : g ≠ 0) (ord : orderOf g = F)
    (le : 3 ≤ F) (size : n < (F+1)^2) : batch n F (labels g F) = true := by
  let : Fact n.Prime := ⟨hp⟩
  exact pack le (by rw [key_label g (zero_mem F),pow_zero,ZMod.val_one])
    (witness hp nz ord size)

end BitRace.Relations
