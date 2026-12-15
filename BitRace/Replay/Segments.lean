import BitRace.ReplayRace

/-! A generator-only transformation for a single fork after a common prefix.
The verifier continues to execute the original choice program. -/
namespace BitRace.Replay.Fallback

variable {S : Type}

/-- An exact deterministic segment. Neither the fork nor the final halt
is included. The residual integer tape and both work stacks are explicit. -/
inductive Walk (K : S → Cmd S) : Config S → Config S → ℕ → Prop where
  | nil (c : Config S) : Walk K c c 0
  | cons {c d f : Config S} {n : ℕ} (step : move K c = .step d) (rest : Walk K d f n) :
      Walk K c f (n+1)

def ticks : ℕ → Tree → Tree
  | 0, t => t
  | i+1, t => .tick (ticks i t)

@[simp] theorem ticks_time (i : ℕ) (t : Tree) (z : Bits) :
    (ticks i t).time z = t.time z + i := by
  induction i <;> simp [ticks, Tree.time, Nat.add_assoc, *]

@[simp] theorem ticks_accept (i : ℕ) (t : Tree) (z : Bits) :
    (ticks i t).accept z = t.accept z := by
  induction i <;> simp [ticks, Tree.accept, *]

@[simp] theorem ticks_leaves (i : ℕ) (t : Tree) :
    (ticks i t).leaves = t.leaves := by
  induction i <;> simp [ticks, Tree.leaves, *]

theorem Walk.run {K : S → Cmd S} {c d : Config S} {i : ℕ} {t : Tree}
    (h : Walk K c d i) (endRun : d.run K t) : c.run K (ticks i t) := by
  induction h with
  | nil => exact endRun
  | @cons c d f i step _ ih =>
    have tail := ih endRun
    rw [ticks]
    cases he : K c.pc <;> simp [move, he] at step
    all_goals subst d
    · exact .read he tail
    · exact .putA he tail
    · exact .getA he tail
    · exact .putB he tail
    · exact .getB he tail

theorem Walk.append {K : S → Cmd S} {c d f : Config S} {i j : ℕ}
    (h : Walk K c d i) (r : Walk K d f j) : Walk K c f (i+j) := by
  induction h with
  | nil => simpa using r
  | cons step _ ih => rw [Nat.succ_add]; exact .cons step (ih r)

/-- Two deterministic tests reached from a common prefix. A, L and R
exclude the fork and both final halts. -/
structure Fork (S : Type) where
  K : S → Cmd S
  q : S
  pivot : ℕ → Config S
  jump : ℕ → Bool → S
  leftEnd : ℕ → Config S
  rightEnd : ℕ → Config S
  A : ℕ → ℕ
  L : ℕ → ℕ
  R : ℕ → ℕ
  left : ℕ → Bool
  right : ℕ → Bool
  prefixRun : ∀ n, Walk K (initial q n) (pivot n) (A n)
  branch : ∀ n, K (pivot n).pc = .toss (jump n)
  firstRun : ∀ n, Walk K {pivot n with pc := jump n false} (leftEnd n) (L n)
  firstHalt : ∀ n, K (leftEnd n).pc = .halt (left n)
  secondRun : ∀ n, Walk K {pivot n with pc := jump n true} (rightEnd n) (R n)
  secondHalt : ∀ n, K (rightEnd n).pc = .halt (right n)
  cover : ∀ n : ℕ, n.Prime ↔ left n = true ∨ right n = true

/-- On a miss the second test starts from the actual residual state and
takes W steps. Its verdict must agree on a miss. No implicit reset of the
read-only tape or stacks is permitted. -/
structure Scheme (S : Type) extends Fork S where
  resumedEnd : ℕ → Config S
  W : ℕ → ℕ
  resume : ∀ n, left n = false →
    Walk K {leftEnd n with pc := jump n true} (resumedEnd n) (W n)
  resumeHalt : ∀ n, left n = false → K (resumedEnd n).pc = .halt (right n)

namespace Scheme

variable (D : Scheme S)

def tree (n : ℕ) : Tree :=
  ticks (D.A n) (.fork (ticks (D.L n) (.halt (D.left n)))
    (ticks (D.R n) (.halt (D.right n))))

/-- Keep the old verifier: the prefix runs once, and the certificate tells
the verifier which test to execute. -/
def plan : Plan S where
  K := D.K
  start := D.q
  tree := D.tree
  runs n := by
    apply (D.prefixRun n).run
    apply Runs.toss (D.branch n)
    · exact (D.firstRun n).run (.halt (D.firstHalt n))
    · exact (D.secondRun n).run (.halt (D.secondHalt n))

@[simp] theorem leaves (n : ℕ) : (D.tree n).leaves = {[false], [true]} := by
  simp [tree, Tree.leaves]

@[simp] theorem accept (n : ℕ) (d : Bool) :
    (D.tree n).accept [d] = if d then D.right n else D.left n := by
  cases d <;> simp [tree, Tree.accept]

theorem time (n : ℕ) (d : Bool) :
    (D.tree n).time [d] + 1 = D.A n + (if d then D.R n else D.L n) + 3 := by
  cases d <;> simp [tree, Tree.time] <;> omega

theorem valid : Valid D.plan.tree := by
  constructor
  · intro n hp
    change ∃ z, (D.tree n).accept z = true
    rcases (D.cover n).mp hp with h | h
    · exact ⟨[false], by simp [h]⟩
    · exact ⟨[true], by simp [h]⟩
  · intro n z h
    change (D.tree n).accept z = true at h
    have hz := Tree.accepted_leaf h
    rw [leaves, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [accept] at h
      exact ⟨(D.cover n).mpr (.inl h), by decide, by simp [budget]; omega⟩
    · rw [accept] at h
      exact ⟨(D.cover n).mpr (.inr h), by decide, by simp [budget]; omega⟩

end Scheme
end BitRace.Replay.Fallback
