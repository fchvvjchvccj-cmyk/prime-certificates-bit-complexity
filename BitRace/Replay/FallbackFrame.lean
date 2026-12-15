import BitRace.Replay.FallbackCompare

/-! A sufficient static noninterference check. A missed first test may
destroy the tapes the second test never reads. There is no need to replay
the prefix or assert a free machine reset. -/
namespace BitRace.Replay.Fallback

variable {S : Type}

structure Mask where
  input : Bool
  stackA : Bool
  stackB : Bool

namespace Mask

variable (m : Mask)

def agrees (a b : Config S) : Prop :=
  a.pc = b.pc ∧ (m.input = true → a.x = b.x) ∧
    (m.stackA = true → a.a = b.a) ∧ (m.stackB = true → a.b = b.b)

/-- Only reads constrain the mask. Writing to an unused stack is harmless.
The set of allowed program counters may be different for different entries. -/
def region (K : S → Cmd S) (inside : S → Prop) : Prop :=
  ∀ q, inside q → match K q with
    | .read j => m.input = true ∧ ∀ z, inside (j z)
    | .getA j => m.stackA = true ∧ ∀ z, inside (j z)
    | .getB j => m.stackB = true ∧ ∀ z, inside (j z)
    | .putA _ q | .putB _ q => inside q
    | .halt _ => True
    | .toss _ => True

private theorem step {K : S → Cmd S} {inside : S → Prop}
    (safe : m.region K inside) {c c' d : Config S} (mem : inside c.pc)
    (eq : m.agrees c c') (h : move K c = .step d) :
    ∃ d', move K c' = .step d' ∧ m.agrees d d' ∧ inside d.pc := by
  obtain ⟨pc, x, a, b⟩ := eq
  have hreg := safe c.pc mem
  cases op : K c.pc <;> simp only [move, op] at h hreg
  all_goals try contradiction
  all_goals
    cases h
    simp only [move, ← pc, op]
    refine ⟨_, rfl, ?_, ?_⟩
  · simp [agrees, x hreg.1]
    exact ⟨a, b⟩
  · exact hreg.2 _
  · exact ⟨rfl, x, fun w => by simp [a w], b⟩
  · exact hreg
  · simp [agrees, a hreg.1]
    exact ⟨x, b⟩
  · exact hreg.2 _
  · exact ⟨rfl, x, a, fun w => by simp [b w]⟩
  · exact hreg
  · simp [agrees, b hreg.1]
    exact ⟨x, a⟩
  · exact hreg.2 _

theorem transfer {K : S → Cmd S} {inside : S → Prop}
    (safe : m.region K inside) {c c' d : Config S} {t : ℕ}
    (mem : inside c.pc) (eq : m.agrees c c') (h : Walk K c d t) :
    ∃ d', Walk K c' d' t ∧ m.agrees d d' := by
  induction h generalizing c' with
  | nil => exact ⟨_, .nil _, eq⟩
  | cons st _ ih =>
    obtain ⟨d', op, close, next⟩ := m.step safe mem eq st
    obtain ⟨f, run, final⟩ := ih next close
    exact ⟨f, .cons op run, final⟩

end Mask

namespace Fork
variable (D : Fork S)

/-- Strong sufficient condition: all three tapes are restored on a miss. -/
def Ready : Prop :=
  ∀ n, D.left n = false →
    (D.leftEnd n).x = (D.pivot n).x ∧ (D.leftEnd n).a = (D.pivot n).a ∧
      (D.leftEnd n).b = (D.pivot n).b

def Framed : Prop :=
  ∀ n, D.left n = false → ∃ (m : Mask) (inside : S → Prop),
    m.region D.K inside ∧ inside (D.jump n true) ∧
    m.agrees {D.pivot n with pc := D.jump n true} {D.leftEnd n with pc := D.jump n true}

theorem framed_of_restored (h : D.Ready) : D.Framed := by
  intro n hn
  obtain ⟨x, a, b⟩ := h n hn
  refine ⟨⟨true, true, true⟩, fun _ => True, ?_, trivial, rfl, fun _ => x.symm,
    fun _ => a.symm, fun _ => b.symm⟩
  intro q _
  cases D.K q <;> simp

/-- Eliminate the secondary trace obligation. The resumed computation
has exactly the same length and final answer as the direct second test. -/
theorem resume_same (frame : D.Framed) :
    ∃ T : Scheme S, T.toFork = D ∧ T.W = D.R := by
  have reach (n : ℕ) : ∃ f, D.left n = false →
      Walk D.K {D.leftEnd n with pc := D.jump n true} f (D.R n) ∧
      D.K f.pc = .halt (D.right n) := by
    by_cases hm : D.left n = false
    · obtain ⟨m, inside, safe, mem, eq⟩ := frame n hm
      obtain ⟨f, run, rel⟩ := m.transfer safe mem eq (D.secondRun n)
      exact ⟨f, fun _ => ⟨run, rel.1 ▸ D.secondHalt n⟩⟩
    · exact ⟨D.rightEnd n, fun e => (hm e).elim⟩
  choose f h using reach
  exact ⟨⟨D, f, D.R, fun n hn => (h n hn).1, fun n hn => (h n hn).2⟩, rfl, rfl⟩

theorem frozen_of_frame [Fintype S] (frame : D.Framed) {m : ℕ}
    (ver : ∀ n : ℕ, m ≤ n.size →
      D.A n + max (D.L n) (D.R n) + 3 < CM.V n.size)
    (miss : EventuallyPrime fun p => D.left p = false → min (D.L p) (D.R p) ≤ CM.gap p.size + 1) :
    D3.Frozen := by
  obtain ⟨T, rfl, same⟩ := D.resume_same frame
  refine T.frozen_of_max ver ?_
  obtain ⟨j, hj⟩ := miss
  refine ⟨j, fun p hp hs h => ?_⟩
  have := hj p hp hs h
  rw [same]
  omega

end Fork
end BitRace.Replay.Fallback
