import BitRace.Replay.StretchRestore

/-! Thread a *bounded* key through a computation and recover it at the next
program boundary. This is address relocation: no extra reads, writes or ticks. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {S T Q : Type} {x a b : Bits} {tree : Tree}

theorem relocate {P : S → Cmd S} {L : T → Cmd T} (e : S → T)
    (ok : ∀ s, L (e s) = embed e (P s)) {s : S} (r : Runs P s x a b tree) :
    Runs L (e s) x a b tree := by
  induction r with
  | halt h => exact .halt (by rw [ok,h];rfl)
  | read h _ ih => exact .read (by rw [ok,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [ok,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [ok,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [ok,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [ok,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [ok,h];rfl) ih

def keyed (L : Q → S → Cmd S) (p : Q × S) : Cmd (Q × S) :=
  embed (Prod.mk p.1) (L p.1 p.2)

theorem keyed_run {L : Q → S → Cmd S} {q : Q} {s : S}
    (r : Runs (L q) s x a b tree) : Runs (keyed L) (q,s) x a b tree :=
  relocate (Prod.mk q) (fun _ => rfl) r

namespace Trim
variable {m u : ℕ}

abbrev Addr (Q : Type) (m u : ℕ) (S : Type) := PC Q m u ⊕ S

theorem finite [Fintype Q] [Fintype S] : Nonempty (Fintype (Addr Q m u S)) :=
  ⟨inferInstance⟩

def program (F : Rule Q m u) (go : Q → S) (L : S → Cmd S) :
    Addr Q m u S → Cmd (Addr Q m u S)
  | .inl t => code F Sum.inl (Sum.inr ∘ go) t
  | .inr s => embed Sum.inr (L s)

theorem connected (F : Rule Q m u) (go : Q → S) (L : S → Cmd S) :
    Linked (program F go L) F Sum.inl (Sum.inr ∘ go) := fun _ => rfl

theorem execute (F : Rule Q m u) (go : Q → S) {P : S → Cmd S} {q : Q}
    {cs : List (Column m)} {ds : List (Column u)} (ok : Cut (trans F q cs).2 ds)
    (r : Runs P (go (trans F q cs).1) x (stack ds a) b tree) :
    Runs (program F go P) (.inl (.entry q)) x (stack cs a) b
      (timed (price m u cs.length ds.length) tree) :=
  run (connected F go P) ok (relocate Sum.inr (fun _ => rfl) r)

end Trim
end BitRace.PowerClass.Stretch
