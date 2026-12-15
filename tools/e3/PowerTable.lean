import tools.e3.PowerPreview

/-! 不同项数使用不同的有限状态空间，所有跳转保持原有指令。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Index := Fin Rad
abbrev Bank (S : Type) := (Σ i : Index, BoardAt (i.val-1) S) ⊕ Sieve S
abbrev Panel (S : Type) := (ReadPlus 0 ⊕ Unit) ⊕ Bank (Unit ⊕ S)

def mapped {T : Type} (f : S → T) : Cmd S → Cmd T
  | .halt v => .halt v
  | .read j => .read (fun v => f (j v))
  | .toss j => .toss (fun v => f (j v))
  | .putA v q => .putA v (f q)
  | .putB v q => .putB v (f q)
  | .getA j => .getA (fun v => f (j v))
  | .getB j => .getB (fun v => f (j v))

theorem reroute {T : Type} (K : T → Cmd T) (f : S → T)
    (eq : ∀ s, K (f s) = mapped f (L s)) {s : S} (run : Runs L s u a v tree) :
    Runs K (f s) u a v tree := by
  induction run with
  | halt h => exact .halt (by rw [eq,h];rfl)
  | read h _ ih => exact .read (by rw [eq,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [eq,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [eq,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [eq,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [eq,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [eq,h];rfl) ih

def slot (i : Index) (x : BoardAt (i.val-1) S) : Bank S := .inl ⟨i,x⟩

def bank (go : Bool → S) (L : S → Cmd S) : Bank S → Cmd (Bank S)
  | .inl ⟨i,x⟩ => mapped (slot i) (mount (i.val-1) go L x)
  | .inr x => mapped .inr (attach go L x)

theorem new_run (go : Bool → S) (i : Index) {q : BoardAt (i.val-1) S}
    (run : Runs (mount (i.val-1) go L) q u a v tree) :
    Runs (bank go L) (slot i q) u a v tree :=
  reroute (bank go L) (slot i) (fun _ => rfl) run

theorem old_run (go : Bool → S) {q : Sieve S}
    (run : Runs (attach go L) q u a v tree) :
    Runs (bank go L) (.inr q) u a v tree :=
  reroute (bank go L) Sum.inr (fun _ => rfl) run

def activeSlot (c : Counter) := c.2 ≠ true ∧ 2 ≤ c.1.val
instance (c : Counter) : Decidable (activeSlot c) := by unfold activeSlot; infer_instance

theorem active_iff (t : ℕ) : activeSlot (tag t) ↔ 2 ≤ t ∧ t < Rad := by
  unfold activeSlot tag
  simp only [ne_eq,decide_eq_true_eq]
  by_cases h : t < Rad
  · rw [Nat.mod_eq_of_lt h];omega
  · omega

def selectSlot (go : Bool → S) (c : Cursor) : Bank S :=
  let i := c.2.2.1
  if activeSlot c.2.2 then slot i (startAt (i.val-1) go (peek (i.val-1) c.1))
  else .inr (jump go (ShapeTest.select c))

def route (go : Bool → S) (c : Meter 0) := selectSlot go c.1

def program (J : Tail S) : Panel S → Cmd (Panel S) :=
  storePlus (route (Early.choose J.q)) (bank (Early.choose J.q) (SingleLate.Wheel.back J.P))

theorem finite [Fintype S] : Nonempty (Fintype (Panel S ⊕ OddPlan.Extra)) := ⟨inferInstance⟩

end BitRace.Replay.Composite.ShapeTest.Power
