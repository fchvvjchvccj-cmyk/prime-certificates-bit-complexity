import BitRace.Replay.LeafLedger

/-! 双栈抽样器的交接帧为两个逆序整数。所有后继都从同一控制地址出发。 -/

namespace BitRace.Focus.Sample

open Replay
variable {A S : Type} {q : S} {L : S → Cmd S} {w fee : ℕ → ℕ}
  {work : ℕ → Bits → ℕ} {ans : ℕ → Bits → Bool}

def Forward (w : ℕ → ℕ) (L : S → Cmd S) (q : S)
    (work : ℕ → Bits → ℕ) (ans : ℕ → Bits → Bool) : Prop :=
  ∀ (n : ℕ) (z : Bits), z.length=w n.size →
    Runs L q [] n.bits.reverse (Marked.base z).bits.reverse
      (TwoTests.ticks (work n z) (ans n z))

structure Source (A : Type) (w fee : ℕ → ℕ) where
  start : A
  program : ∀ {S : Type}, (S → Cmd S) → S → (A ⊕ S → Cmd (A ⊕ S))
  run : ∀ {S : Type} {L : S → Cmd S} {q : S} {work ans},
    Forward w L q work ans → ∀ n : ℕ, Draw (program L q) (.inl start) n.bits [] []
      (w n.size) (fee n.size) (work n) (ans n)

def regular (C : ℕ) : Source (PC C) (width C) (Sample.fee C) where
  start := .input
  program := table C
  run h n := all C n (h n)

namespace Source
variable (U : Source A w fee) (r : Forward w L q work ans)

noncomputable def wire (r : Forward w L q work ans) : Plan (A ⊕ S) where
  K := U.program L q
  start := .inl U.start
  tree n := (U.run r n).choose
  runs n := (U.run r n).choose_spec.1

theorem book : Ledger (U.wire r) w (fun n z => fee n.size+work n z) ans where
  leaf n := (U.run r n).choose_spec.2.1
  time n z h := ((U.run r n).choose_spec.2.2 z h).1
  accepts n z h := ((U.run r n).choose_spec.2.2 z h).2

end Source

end BitRace.Focus.Sample
