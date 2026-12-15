import BitRace.Replay.StretchPairedPrune

/-!
Recompile the exact ordinary-residue terminal with only two integer
registers for all quotient carries. Both whole branches and all
intermediate multiplication and rewind states use the restricted
numbering. The simulation preserves the complete old tree, and in
particular the old charge, not a shorter extrapolation.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Refit

open Prune Gearbox Replay

variable {K J n : ℕ} {S : Type} {ok : S → Prop} {exit : S}

abbrev Rotor (K : ℕ) := Trim.PC (Register K) (5*K+1) (5*K+1)

abbrev Site (K : ℕ) :=
  (Bool × Lathe.Prep K) ⊕ (Block K × Option (Horner.Guess K) × Rotor K)

def machine (K : ℕ) : Lens (Lathe.Place K) (Site K) :=
  fork (identity _) (keep _ (keep _ (phase (register K) _ _)))

variable {f : Lathe.Place K → S}

theorem turn (incl : ∀ p, (machine K).ok p → ok (f p)) (b : Bool) (a : Block K) :
    ok (Lathe.turn f b a) := by
  cases b with
  | false => exact incl (Lathe.beginAt a) (Prune.first K)
  | true => exact incl (Lathe.port K false) True.intro

theorem finish (incl : ∀ p, (machine K).ok p → ok (f p)) (out : ok exit)
    (mode : Bool) (v : Lathe.Ready K) : ok (Lathe.finish f exit mode v) := by
  cases mode with
  | false => exact out
  | true => exact incl (Lathe.beginAt v.1) (Prune.first K)

theorem body (e : Wire K) (sq : Bool)
    (incl : ∀ p, (machine K).ok p → ok (f p)) (out : ok exit)
    (p : Lathe.Place K) (h : (machine K).ok p) :
    clean ok (Lathe.code e sq f exit p) := by
  rcases p with ⟨m,i⟩ | ⟨a,d,i⟩
  · rw [Lathe.code]
    exact ordinary (fun j => incl (.inl (m,j)) True.intro) (finish incl out m) i
  cases d with
  | none =>
    rw [Lathe.code]
    exact trim (Prune.step e a none) (fun j v => incl (.inr (a,none,j)) v)
      (fun q _ => incl (.inr (a,some (Horner.pick q.taps q.rem),.entry (Gearbox.blank K))) (Prune.first K))
      i h
  | some r =>
    rw [Lathe.code]
    exact trim (Prune.step e a (some r)) (fun j v => incl (.inr (a,some r,j)) v)
      (fun q _ => turn incl q.flag q.feed) i h

abbrev UnitRun (K : ℕ) := Fin 3 × Site K

def runLens (K : ℕ) : Lens (Sextet.Trip K) (UnitRun K) :=
  keep _ (machine K)

theorem continueTrip {g : Sextet.Trip K → S}
    (incl : ∀ t, (runLens K).ok t → ok (g t)) (out : ok exit)
    (j : Fin 3) : ok (Sextet.later g exit j) := by
  unfold Sextet.later
  split
  · exact incl _ True.intro
  exact out

theorem portion {g : Sextet.Trip K → S} (e : Wire K)
    (incl : ∀ t, (runLens K).ok t → ok (g t)) (out : ok exit)
    (t : Sextet.Trip K) (h : (runLens K).ok t) : clean ok (Sextet.portion e g exit t) :=
  body e true (f:=fun p => g (t.1,p)) (fun p v => incl (t.1,p) v)
    (continueTrip incl out t.1) t.2 h

abbrev Loop (K : ℕ) :=
  ReadSigns.PC K ⊕ (Bool × (UnitRun K ⊕ (UnitRun K ⊕ ReadSigns.PC K)))

def paired (K : ℕ) : Lens (Sextet.Place K) (Loop K) :=
  fork (identity _) (keep _ (fork (runLens K) (fork (runLens K) (identity _))))

theorem both {g : Sextet.Place K → S} {go : Bool → S} (e : Wire K)
    (incl : ∀ t, (paired K).ok t → ok (g t)) (out : ∀ b, ok (go b))
    (t : Sextet.Place K) (h : (paired K).ok t) : clean ok (Sextet.code e g go t) := by
  rcases t with i | ⟨live,i|i|i⟩
  · rw [Sextet.code]
    exact ordinary (f:=g ∘ Sum.inl) (go:=ReadSigns.target true (Sextet.start g))
      (fun c => incl (.inl c) True.intro)
      (fun v => incl (.inr (ReadSigns.vote true (ReadSigns.report v 0 0 0 0),
        .inl (Sextet.entrance K))) True.intro) i
  · rw [Sextet.code]
    exact portion e (g:=Sextet.left g live) (fun v s => incl (.inr (live,.inl v)) s)
      (incl (.inr (live,.inr (.inl (Sextet.entrance K)))) True.intro) i h
  · rw [Sextet.code]
    exact portion (Sextet.opposite e) (g:=Sextet.right g live)
      (fun v s => incl (.inr (live,.inr (.inl v))) s)
      (incl (.inr (live,.inr (.inr (.entry ReadSigns.fresh)))) True.intro) i h
  rw [Sextet.code]
  exact ordinary (f:=Sextet.closing g live) (go:=ReadSigns.target false (Sextet.finish go live))
    (fun c => incl (.inr (live,.inr (.inr c))) True.intro)
    (fun v => out (live && ReadSigns.vote false (ReadSigns.report v 0 0 0 0))) i

abbrev Control (K : ℕ) := (Loop K ⊕ ReadSigns.PC K) ⊕ Bool

def core (K : ℕ) : Lens (Meter.Control K) (Control K) :=
  fork (fork (paired K) (identity _)) (identity _)

theorem safe (e : Wire K) (i : Meter.Control K) (v : (core K).ok i) :
    clean (core K).ok (Meter.code e i) := by
  rcases i with (i|i)|b
  · rw [Meter.code]
    exact both e (g:=fun j => Sum.inl (Sum.inl j)) (go:=Sum.inr)
      (fun _ h => h) (fun _ => True.intro) i v
  · rw [Meter.code]
    exact ordinary (ok:=(core K).ok) (f:=fun j => .inl (.inr j)) (go:=ReadSigns.target false Sum.inr)
      (fun _ => True.intro) (fun _ => True.intro) i
  exact True.intro

def code (e : Wire K) := prune (core K) (Meter.code e)

def entry (K : ℕ) (high : Bool) := (core K).slim (Meter.entry K high)

theorem execute [NeZero n] (e : Wire K) (high : Bool)
    (hk : 0<K) (pos : 0<J) (large : 1<n) (fit : n<(2^K)^J)
    (x y : ZMod n) (w p q : Bits) :
    Runs (code e) (entry K high) w (stack (Sextet.row e J x y) p) q
      (timed (Meter.fee high K J) (.halt (Meter.result high x y))) :=
  simulate (core K) (safe e) (by cases high <;> exact True.intro)
    (Meter.execute e high hk pos large fit x y w p q)

theorem exitBits (e : Wire K) (ok : Bool) : code e (.inr ok) = .halt ok := rfl

theorem finite (K : ℕ) : Nonempty (Fintype (Control K)) := ⟨inferInstance⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Refit
