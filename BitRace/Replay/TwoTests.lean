import BitRace.Replay.Bridge

/-! One fair bit selects between two independently designed sufficient tests.
Neither test has to recognize every prime. -/
namespace BitRace.Replay.TwoTests

open Machines

variable {S : Type}

/-- Use a common finite carrier, such as the disjoint sum of the two state types. -/
structure Tests (S : Type) where
  K : Bool → S → UniformPair.Cmd S
  q : Bool → S
  yes : ℕ → Bool → Bool
  steps : ℕ → Bool → ℕ
  skips : ℕ → Bool → ℕ
  trace : ∀ (n : ℕ) (d : Bool),
    Trace (K d) (yes n d) (q d) n.bits [] [] (steps n d) (skips n d)
  cover : ∀ n : ℕ, n.Prime ↔ yes n false = true ∨ yes n true = true

def ticks : ℕ → Bool → Tree
  | 0, ok => .halt ok
  | n+1, ok => .tick (ticks n ok)

@[simp] theorem ticks_leaves (m : ℕ) (ok : Bool) : (ticks m ok).leaves = {[]} := by
  induction m <;> simp [ticks, Tree.leaves, *]

@[simp] theorem ticks_accept (m : ℕ) (ok : Bool) (z : Bits) :
    (ticks m ok).accept z = (ok && z.isEmpty) := by
  induction m <;> simp [ticks, Tree.accept, *]

@[simp] theorem ticks_time (m : ℕ) (ok : Bool) (z : Bits) :
    (ticks m ok).time z = m + 1 := by
  induction m <;> simp [ticks, Tree.time, *]

/-- The skip case is unreachable on the compressed paths used below. -/
def embed (d : Bool) : UniformPair.Cmd S → Cmd (Option (Bool × S))
  | .stop flag => .halt flag
  | .read j => .read (fun bit => some (d, j bit))
  | .putA bit s => .putA bit (some (d, s))
  | .getA j => .getA (fun bit => some (d, j bit))
  | .putB bit s => .putB bit (some (d, s))
  | .getB j => .getB (fun bit => some (d, j bit))
  | .skip _ => .halt false

private theorem lift_trace {M : S → UniformPair.Cmd S} {v : Bool} {s : S}
    {x a b : Bits} {t z : ℕ} (h : Trace M v s x a b t z)
    (L : Option (Bool × S) → Cmd (Option (Bool × S))) (d : Bool)
    (eq : ∀ q, L (some (d, q)) = embed d (M q)) (hz : z = 0) :
    Runs L (some (d, s)) x a b (ticks (t-1) v) := by
  induction h with
  | stop ins => exact .halt (by rw [eq, ins]; rfl)
  | skip => contradiction
  | read ins tail ih | putA ins tail ih | getA ins tail ih | putB ins tail ih | getB ins tail ih =>
    have := tail.lt
    rw [Nat.add_sub_cancel, show _ = _ - 1 + 1 from (Nat.sub_add_cancel
      (show 1 ≤ _ from lt_of_le_of_lt (Nat.zero_le _) this)).symm, ticks]
    first
    | exact .read (by rw [eq, ins]; rfl) (ih hz)
    | exact .putA (by rw [eq, ins]; rfl) (ih hz)
    | exact .getA (by rw [eq, ins]; rfl) (ih hz)
    | exact .putB (by rw [eq, ins]; rfl) (ih hz)
    | exact .getB (by rw [eq, ins]; rfl) (ih hz)

namespace Tests

variable (D : Tests S)

def u (n : ℕ) (d : Bool) := D.steps n d - D.skips n d

theorem pos (n : ℕ) (d : Bool) : 0 < D.u n d := Nat.sub_pos_of_lt (D.trace n d).lt

noncomputable def control : Option (Bool × (S ⊕ Bool)) → Cmd (Option (Bool × (S ⊕ Bool)))
  | none => .toss (fun d => some (d, .inl (D.q d)))
  | some (d, s) => embed d (compress (D.K d) s)

def tree (n : ℕ) : Tree :=
  .fork (ticks (D.u n false - 1) (D.yes n false)) (ticks (D.u n true - 1) (D.yes n true))

noncomputable def plan : Plan (Option (Bool × (S ⊕ Bool))) where
  K := D.control
  start := none
  tree := D.tree
  runs n := by
    apply Runs.toss (j := fun d => some (d, .inl (D.q d))) rfl
    · exact lift_trace (D.trace n false).compressed D.control false (fun _ => rfl) rfl
    · exact lift_trace (D.trace n true).compressed D.control true (fun _ => rfl) rfl

@[simp] theorem leaves (n : ℕ) : (D.tree n).leaves = {[false], [true]} := by
  simp [tree, Tree.leaves]

@[simp] theorem accept (n : ℕ) (d : Bool) : (D.tree n).accept [d] = D.yes n d := by
  cases d <;> simp [tree, Tree.accept]

@[simp] theorem time (n : ℕ) (d : Bool) : (D.tree n).time [d] = D.u n d + 1 := by
  cases d <;> simp [tree, Tree.time, Nat.sub_add_cancel (D.pos _ _)]

theorem valid : Valid D.tree := by
  constructor
  · intro n hp
    rcases (D.cover n).mp hp with h | h
    · exact ⟨[false], by rw [accept]; exact h⟩
    · exact ⟨[true], by rw [accept]; exact h⟩
  · intro n z h
    have mem := Tree.accepted_leaf h
    rw [leaves, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · rw [accept] at h
      exact ⟨(D.cover n).mpr (.inl h), by decide, by simp [budget]; omega⟩
    · rw [accept] at h
      exact ⟨(D.cover n).mpr (.inr h), by decide, by simp [budget]; omega⟩

/-- Exact number of winning branches, between zero and two. -/
def wins (n : ℕ) := (D.yes n false).toNat + (D.yes n true).toNat

theorem mass_twice (n : ℕ) : 2 * (D.tree n).mass = (D.wins n : ℚ) := by
  unfold Tree.mass Tree.good wins
  rw [leaves]
  rw [Finset.sum_filter]
  simp [Finset.sum_insert, weight]
  cases D.yes n false <;> cases D.yes n true <;> norm_num

/-- A toss plus a copied bit, or a toss plus an end check, costs exactly two. -/
theorem pays_iff (n b : ℕ) :
    (D.tree n).Pays b ↔ D.u n false + D.u n true + 4 < CM.U b * D.wins n := by
  have h := D.mass_twice n
  unfold Tree.Pays
  rw [leaves]
  simp [Finset.sum_insert, weight, Tree.cost]
  have eq : (CM.U b : ℚ) * D.wins n = 2 * ((CM.U b : ℚ) * (D.tree n).mass) := by
    rw [← h]; ring
  rw [← Nat.cast_lt (α := ℚ) (m := D.u n false + D.u n true + 4)]
  push_cast
  rw [eq]
  constructor <;> intro hs <;> linarith

theorem verify_iff (b : ℕ) :
    VerifyAll D.tree b ↔ ∀ n : ℕ, n.size = b → ∀ d, D.u n d + 2 < CM.V b := by
  constructor
  · intro h n hn d
    have ht := h n hn [d] (by cases d <;> simp)
    rw [time] at ht
    exact ht
  · intro h n hn z hz
    rw [leaves, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [time]
    · exact h n hn false
    · exact h n hn true

theorem frozen [Fintype S] {b₀ : ℕ}
    (he : ∀ b ≥ b₀, ∀ n : ℕ, n.size = b → ∀ d, D.u n d + 2 < CM.V b)
    (hf : ∀ b ≥ b₀, ∀ p : ℕ, p.Prime → p.size = b →
      D.u p false + D.u p true + 4 < CM.U b * D.wins p) : D3.Frozen :=
  frozen_of_replay D.plan D.valid (E := b₀) (F := b₀)
    (fun b hb => (D.verify_iff b).mpr (he b hb))
    (fun b hb p hp hs => (D.pays_iff p b).mpr (hf b hb p hp hs))

end Tests
end BitRace.Replay.TwoTests
