import BitRace.Replay.LogDraw

/-! 固定控制表。计数器和行列长度全在双栈中，控制地址只保存常数倍数及一位暂存数据。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

noncomputable section

inductive PC (C : ℕ) where
  | input | keep (v : Bool) | pin | carry | bump | high | undo | low
  | edge | count | mark | cut | t0 | t1 | t2
  | row | move | stash | test | mid | add
  | back (step : Bool) | copy (step : Bool)
  | endRow | dropOne | reset
  | toss (r : Fin (2*C+1)) | save (r : Fin (2*C+1)) (v : Bool)
  | extra | lastBit (v : Bool) | close
  deriving Fintype

end

variable {C : ℕ} {S : Type} {L : S → Cmd S} {q : S}
  {a b u : Bits} {tree : Tree}

def go (r : Fin (2*C+1)) : PC C :=
  if r.val=0 then .row else .toss r

def down (r : Fin (2*C+1)) : Fin (2*C+1) := ⟨r.val-1,by omega⟩

def table (C : ℕ) (L : S → Cmd S) (q : S) : PC C ⊕ S → Cmd (PC C ⊕ S)
  | .inr s => Frame.Watch.lift (L s)
  | .inl .input => .read (fun o => .inl (match o with
      | some v => .keep v
      | none => .edge))
  | .inl (.keep v) => .putA v (.inl .pin)
  | .inl .pin => .putA false (.inl .carry)
  | .inl .carry => .getB (fun o => .inl (if o.getD false then .bump else .high))
  | .inl .bump => .putA true (.inl .carry)
  | .inl .high => .putB true (.inl .undo)
  | .inl .undo => .getA (fun o => .inl (if o.getD false then .low else .input))
  | .inl .low => .putB false (.inl .undo)
  | .inl .edge => .putA false (.inl .count)
  | .inl .count => .getB (fun o => .inl (if o.isSome then .mark else .cut))
  | .inl .mark => .putA true (.inl .count)
  | .inl .cut => .putA false (.inl .t0)
  | .inl .t0 => .putB true (.inl .t1)
  | .inl .t1 => .putB true (.inl .t2)
  | .inl .t2 => .putB false (.inl .row)
  | .inl .row => .putB false (.inl .move)
  | .inl .move => .getA (fun o => .inl (if o.getD false then .stash else .test))
  | .inl .stash => .putB true (.inl .move)
  | .inl .test => .getA (fun o => .inl (if o.getD false then .mid else .endRow))
  | .inl .mid => .putA false (.inl .add)
  | .inl .add => .putA true (.inl (.back true))
  | .inl (.back step) => .getB (fun o => .inl (if o.getD false then .copy step
      else if step then go (Fin.last (2*C)) else .dropOne))
  | .inl (.copy step) => .putA true (.inl (.back step))
  | .inl .endRow => .putA false (.inl (.back false))
  | .inl .dropOne => .getA (fun o => .inl (if o.getD false then .reset else .extra))
  | .inl .reset => .putA false (.inl .row)
  | .inl (.toss r) => .toss (fun v => .inl (.save r v))
  | .inl (.save r v) => .putB v (.inl (go (down r)))
  | .inl .extra => .toss (fun v => .inl (.lastBit v))
  | .inl (.lastBit v) => .putB v (.inl .close)
  | .inl .close => .putB true (.inr q)

theorem resume (C : ℕ) (q : S) {s : S} (r : Runs L s u a b tree) :
    Runs (table C L q) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

abbrev band (i : ℕ) (a : Bits) : Bits := List.replicate i true ++ a

theorem band_succ (i : ℕ) (a : Bits) : band (i+1) a = true :: band i a := by
  simp [band, List.replicate_succ]

theorem band_end (i : ℕ) (a : Bits) : band i (true::a) = band (i+1) a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [band_succ i, ih, band_succ (i+1)]

abbrev Skip (C : ℕ) (L : S → Cmd S) (q : S)
    (j : PC C) (u a b : Bits) (j' : PC C) (u' a' b' : Bits) (k : ℕ) :=
  Step (table C L q) (.inl j) u a b (.inl j') u' a' b' k

end BitRace.Focus.Sample
