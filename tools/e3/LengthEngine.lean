import tools.e3.LengthBound

/-! 每次增大候选都在另一栈留下一个真位。到达位长时已恢复原全一串。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Engine (S : Type) := (Mode × PC State 3) ⊕ Stage ⊕ Bool ⊕ S

def enter : Stage → Engine S
  | .inl m => .inl (m,.enter false (start (grow m)))
  | .inr y => .inr (.inr (.inl y))

def link (m : Mode) : PC State 3 → Engine S
  | .done q =>
    let p := after m (resolve q)
    if grow m then .inr (.inl p) else enter p
  | pc => .inl (m,pc)

def engine (go : Bool → S) (L : S → Cmd S) : Engine S → Cmd (Engine S)
  | .inl (m,pc) => command (act action) (link m) pc
  | .inr (.inl p) => .putB true (enter p)
  | .inr (.inr (.inl y)) => .getA (fun t => match t with
    | some _ => enter (.inr y)
    | none => .inr (.inr (.inr (go y))))
  | .inr (.inr (.inr q)) => mapped (fun s => .inr (.inr (.inr s))) (L q)

theorem wired (go : Bool → S) (m : Mode) :
    Connected (engine go L) (act action) (link m) := by
  intro pc h
  cases pc with
  | done q => exact (h q rfl).elim
  | _ => rfl

theorem clear_rows (go : Bool → S) (a : Bits) (run : Runs L (go y) u [] v tree) :
    Runs (engine go L) (enter (.inr y)) u a v (timed (a.length+1) tree) := by
  induction a with
  | nil =>
    rw [timed_succ]
    exact .getA rfl (reroute (L:=L) (engine go L) (fun s => .inr (.inr (.inr s))) (fun _ => rfl) run)
  | cons x a ih =>
    rw [List.length_cons,timed_succ]
    exact .getA rfl ih

theorem length_stack (s b d r : ℕ) : (stack (rows s b d r) []).length = 4*s+1 := by
  induction s generalizing b d r with
  | zero => rfl
  | succ s ih =>
    change (stack (rows s (b/2) (d/2) (r/2)) []).length + 4 = _
    rw [ih]; omega

theorem increasing {p : Stage} (path : Path b p d r y i j) : d ≤ i := by
  induction path with
  | done => exact le_rfl
  | step _ _ _ ih =>
    unfold nextD at ih
    split at ih <;> omega

theorem execute (go : Bool → S) {p : Stage} (path : Path b p d r y i j)
    (room : b < 2^s) (run : Runs L (go y) u [] (List.replicate i true) tree) :
    Runs (engine go L) (enter p) u (stack (rows s b d r) []) (List.replicate d true)
      (timed (j*cost 3 s + (i-d) + (4*s+2)) tree) := by
  induction path with
  | @done y d r =>
    have a := clear_rows go (stack (rows s b d r) []) run
    rw [length_stack] at a
    simpa using a
  | @step m d r y i j hd hr tail ih =>
    have le := increasing tail
    have rest := ih run
    have hh := trip_eq s b d r (grow m) room (hd.trans room) (hr.imp_right (·.trans room))
    rw [Nat.succ_mul,show j*cost 3 s+cost 3 s+(i-d)+(4*s+2) =
      cost 3 (rows s b d r).length + (j*cost 3 s+(i-d)+(4*s+2)) by rw [row_length];omega,
      timed_add]
    apply both_runs (wired go m) (q := start (grow m))
    rw [hh.1,link,hh.2]
    unfold dest nextD nextR at *
    cases eq : grow m
    · simp only [eq,Bool.false_eq_true,ite_false] at rest ⊢
      exact rest
    · simp only [eq,ite_true] at rest le ⊢
      rw [show j*cost 3 s+(i-d)+(4*s+2) =
        j*cost 3 s+(i-(d+1))+(4*s+2)+1 by omega,timed_succ]
      rw [List.replicate_succ] at rest
      exact .putB rfl rest

end BitRace.Replay.Composite.LengthGate
