import BitRace.Model

/-! A finite execution tree for a single input. Ticks are deterministic instructions,
forks request one bit, and the halt instruction costs one step. -/
namespace BitRace.Replay

inductive Tree where
  | halt (ok : Bool)
  | tick (next : Tree)
  | fork (left right : Tree)

namespace Tree

def leaves : Tree → Finset Bits
  | .halt _ => {[]}
  | .tick t => t.leaves
  | .fork l r => l.leaves.image (List.cons false) ∪ r.leaves.image (List.cons true)

@[simp] theorem nil_not_mem (l r : Tree) : [] ∉ (fork l r).leaves := by
  simp [leaves]

@[simp] theorem left_mem {l r : Tree} {z : Bits} :
    false :: z ∈ (fork l r).leaves ↔ z ∈ l.leaves := by simp [leaves]

@[simp] theorem right_mem {l r : Tree} {z : Bits} :
    true :: z ∈ (fork l r).leaves ↔ z ∈ r.leaves := by simp [leaves]

/-- Extra trailing bits and truncated choices both give a false answer. -/
def accept : Tree → Bits → Bool
  | .halt ok, z => ok && z.isEmpty
  | .tick t, z => t.accept z
  | .fork _ _, [] => false
  | .fork l _, false :: z => l.accept z
  | .fork _ r, true :: z => r.accept z

/-- On a truncated input the last failed read replaces a halt. -/
def time : Tree → Bits → ℕ
  | .halt _, _ | .fork _ _, [] => 1
  | .tick t, z => t.time z + 1
  | .fork l _, false :: z => l.time z + 1
  | .fork _ r, true :: z => r.time z + 1

theorem time_pos (t : Tree) (z : Bits) : 0 < t.time z := by
  cases t with
  | halt | tick => simp [time]
  | fork => cases z with
    | nil => simp [time]
    | cons a z => cases a <;> simp [time]

theorem accepted_leaf {t : Tree} {z : Bits} (h : t.accept z = true) : z ∈ t.leaves := by
  induction t generalizing z with
  | halt ok => cases z <;> simp_all [accept, leaves]
  | tick _ ih => exact ih h
  | fork _ _ ihl ihr =>
    cases z with
    | nil => contradiction
    | cons a z =>
      cases a
      · exact left_mem.mpr (ihl h)
      · exact right_mem.mpr (ihr h)

theorem leaf_length {t : Tree} {z : Bits} (h : z ∈ t.leaves) : z.length < t.time z := by
  induction t generalizing z with
  | halt => simp [leaves] at h; subst z; exact Nat.zero_lt_one
  | tick _ ih => exact Nat.lt_succ_of_lt (ih h)
  | fork _ _ ihl ihr =>
    cases z with
    | nil => exact (nil_not_mem _ _ h).elim
    | cons a z =>
      cases a
      · exact Nat.succ_lt_succ (ihl (left_mem.mp h))
      · exact Nat.succ_lt_succ (ihr (right_mem.mp h))

/-- Every malformed word is no slower than a complete leaf. This covers all
malformed words, regardless of their length. -/
theorem dominated (t : Tree) (c : Bits) :
    ∃ z ∈ t.leaves, t.time c ≤ t.time z := by
  induction t generalizing c with
  | halt => exact ⟨[], Finset.mem_singleton_self _, le_rfl⟩
  | tick _ ih =>
    obtain ⟨z, hz, ht⟩ := ih c
    exact ⟨z, hz, Nat.succ_le_succ ht⟩
  | fork l r ihl ihr =>
    cases c with
    | nil =>
      obtain ⟨z, hz, _⟩ := ihl []
      exact ⟨false :: z, left_mem.mpr hz, time_pos _ _⟩
    | cons a c =>
      cases a
      · obtain ⟨z, hz, ht⟩ := ihl c
        exact ⟨false :: z, left_mem.mpr hz, Nat.succ_le_succ ht⟩
      · obtain ⟨z, hz, ht⟩ := ihr c
        exact ⟨true :: z, right_mem.mpr hz, Nat.succ_le_succ ht⟩

theorem prefix_free (t : Tree) {u w : Bits} (hu : u ∈ t.leaves) (hw : w ∈ t.leaves)
    (h : u <+: w) : u = w := by
  induction t generalizing u w with
  | halt => simp [leaves] at hu hw; exact hu.trans hw.symm
  | tick _ ih => exact ih hu hw h
  | fork l r ihl ihr =>
    rcases h with ⟨s, rfl⟩
    cases u with
    | nil => exact (nil_not_mem _ _ hu).elim
    | cons a u =>
      cases a
      · exact congrArg (List.cons false)
          (ihl (left_mem.mp hu) (left_mem.mp hw) ⟨s, rfl⟩)
      · exact congrArg (List.cons true)
          (ihr (right_mem.mp hu) (right_mem.mp hw) ⟨s, rfl⟩)

theorem branch_sum (c : Bool) (S : Finset Bits) :
    (S.image (List.cons c)).sum weight = S.sum weight / 2 := by
  rw [Finset.sum_image (by intro x _ y _ h; exact (List.cons.inj h).2), div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [weight, List.length_cons, pow_succ, weight]
  ring

theorem mass_one (t : Tree) : t.leaves.sum weight = 1 := by
  induction t with
  | halt => simp [leaves, weight]
  | tick _ ih => exact ih
  | fork l r ihl ihr =>
    have hd : Disjoint (l.leaves.image (List.cons false)) (r.leaves.image (List.cons true)) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
      simp at hy
    rw [leaves, Finset.sum_union hd, branch_sum, branch_sum, ihl, ihr]
    norm_num

end Tree
end BitRace.Replay
