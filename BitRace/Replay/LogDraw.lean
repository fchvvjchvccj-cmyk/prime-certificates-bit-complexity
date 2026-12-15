import BitRace.Replay.FocusFrozen

/-! 等长随机树。每个选择位在核心中恰收一次抛币和一次压栈，输出复制由重放编译器另计。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

variable {S : Type} {P : S → Cmd S} {q q' : S} {u a b u' a' b' : Bits}
  {d t k : ℕ} {work : Bits → ℕ} {ans : Bits → Bool}

def Draw (P : S → Cmd S) (q : S) (u a b : Bits) (d t : ℕ)
    (work : Bits → ℕ) (ans : Bits → Bool) : Prop :=
  ∃ tree, Runs P q u a b tree ∧ (∀ z, z ∈ tree.leaves ↔ z.length=d) ∧
    ∀ z, z.length=d → tree.time z=t+work z ∧ tree.accept z=ans z

def Step (P : S → Cmd S) (q : S) (u a b : Bits)
    (q' : S) (u' a' b' : Bits) (k : ℕ) : Prop :=
  ∀ ⦃tree⦄, Runs P q' u' a' b' tree → Runs P q u a b (timed k tree)

theorem Step.trans {q'' : S} {u'' a'' b'' : Bits}
    (h : Step P q u a b q' u' a' b' k)
    (g : Step P q' u' a' b' q'' u'' a'' b'' t) :
    Step P q u a b q'' u'' a'' b'' (k+t) := by
  intro tree r
  rw [timed_add]
  exact h (g r)

theorem Step.draw (h : Step P q u a b q' u' a' b' k)
    (g : Draw P q' u' a' b' d t work ans) :
    Draw P q u a b d (k+t) work ans := by
  obtain ⟨tree,r,l,e⟩ := g
  refine ⟨timed k tree, h r, ?_, ?_⟩
  · clear h
    induction k with
    | zero => exact l
    | succ k ih => rw [timed_succ]; exact ih
  · intro z len
    refine ⟨?_,?_⟩
    · rw [timed_time,(e z len).1]
      omega
    · clear h
      induction k with
      | zero => exact (e z len).2
      | succ k ih => rw [timed_succ]; exact ih

theorem Draw.coin {j : Bool → S} (ins : P q = .toss j)
    (put : ∀ v, P (j v) = .putB v q')
    (h : ∀ v, Draw P q' u a (v::b) d t (fun z => work (v::z)) (fun z => ans (v::z))) :
    Draw P q u a b (d+1) (2+t) work ans := by
  obtain ⟨l,rl,ll,el⟩ := h false
  obtain ⟨r,rr,lr,er⟩ := h true
  refine ⟨_, .toss ins (.putB (put false) rl) (.putB (put true) rr), ?_, ?_⟩
  · rintro (_|⟨v,z⟩)
    · simp
    · cases v <;> simp [Tree.leaves,ll,lr]
  · rintro (_|⟨v,z⟩) len
    · simp at len
    · have len' : z.length = d := Nat.succ.inj len
      cases v
      · rw [Tree.time, Tree.time, (el z len').1]
        exact ⟨by dsimp only; omega,(el z len').2⟩
      · rw [Tree.time, Tree.time, (er z len').1]
        exact ⟨by dsimp only; omega,(er z len').2⟩

theorem Draw.finish
    (r : Runs P q u a b (TwoTests.ticks (work []) (ans []))) :
    Draw P q u a b 0 1 work ans := by
  refine ⟨_,r,by simp,?_⟩
  intro z len
  rw [List.length_eq_zero_iff.mp len]
  simp [Nat.add_comm]

end BitRace.Focus.Sample
