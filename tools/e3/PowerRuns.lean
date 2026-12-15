import tools.e3.PowerPath

/-! 把每次进位扫描编译到已有装载器和恢复器之间，未改变双栈布局。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

variable {st : Bool}
def primeFlag (d : ℕ) := decide (d+2).Prime

abbrev Motor (d : ℕ) (S : Type) := (Bool × PC (Head d) 2) ⊕ S

def connect (go : Bool → S) (f : Bool) : PC (Head d) 2 → Motor d S
  | .done q =>
    let out := judge f q.1
    match out.2 with
    | none => .inl (out.1,.enter false (beginAt d))
    | some y => .inr (go y)
  | pc => .inl (f,pc)

def motor (d : ℕ) (go : Bool → S) (L : S → Cmd S) : Motor d S → Cmd (Motor d S)
  | .inl (f,pc) => command (act (pass d)) (connect go f) pc
  | .inr s => lift (L s)

theorem motor_connected (go : Bool → S) (f : Bool) :
    Connected (motor d go L) (act (pass d)) (connect go f) := by
  intro r h
  cases r with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem continue_motor (go : Bool → S) {s : S}
    (r : Runs L s u a v tree) : Runs (motor d go L) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [motor,h];rfl)
  | read h _ ih => exact .read (by rw [motor,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [motor,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [motor,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [motor,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [motor,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [motor,h];rfl) ih

theorem runJourney (go : Bool → S) {y : Bool} (p : Journey d st xs y j)
    (r : Runs L (go y) u (stack (tape ((down d)^[j] xs)) a) v tree) :
    Runs (motor d go L) (.inl (st,.enter false (beginAt d))) u (stack (tape xs) a) v
      (timed (j*cost 2 (tape xs).length) tree) := by
  induction p with
  | @stop f xs y h =>
    rw [one_mul]
    apply both_runs (motor_connected (d:=d) go f) (q := beginAt d)
    rw [trip,connect]
    unfold pick at h
    simp only [h]
    exact continue_motor _ r
  | @next f xs y j h _ ih =>
    rw [add_mul,one_mul,add_comm, timed_add]
    apply both_runs (motor_connected (d:=d) go f) (q := beginAt d)
    rw [trip,connect]
    unfold pick at h
    simp only [h]
    rw [Function.iterate_succ_apply] at r
    have rest := ih r
    rw [same_size d xs] at rest
    exact rest


abbrev BoardAt (d : ℕ) (S : Type) := Load ⊕ Motor d (Exit ⊕ S)

def mount (d : ℕ) (go : Bool → S) (L : S → Cmd S) : BoardAt d S → Cmd (BoardAt d S) :=
  Frame.mirror (loader (.inl ((primeFlag d),.enter false (beginAt d))) (motor d back (unload go (Frame.mirror L))))


theorem mount_finite [Fintype S] : Nonempty (Fintype (BoardAt d S)) := ⟨inferInstance⟩

theorem mounted (go : Bool → S) {y : Bool} (p : Journey d (primeFlag d) xs y j) (w : Bits)
    (shape : tape xs = cells w) (r : Runs L (go y) u (true::w).reverse v tree) :
    Runs (mount d go L) (.inl .init) u (true::w).reverse v
      (timed (Stride.bill (w.length+1) j) tree) := by
  have len : (tape xs).length = w.length := by simp [shape,cells]
  have price : Stride.bill (w.length+1) j =
      4*w.length+3+(j*cost 2 (tape xs).length + (4*w.length+2)) := by
    rw [len];unfold Stride.bill;simp;omega
  rw [price,timed_add,timed_add (j*cost 2 (tape xs).length)]
  apply Frame.swapped
  apply load
  rw [← shape]
  apply runJourney back p
  rw [show 4*w.length+2=4*w.length+1+1 by omega,timed_succ]
  refine .putB rfl ?_
  have endEq : erase (tape ((down d)^[j] xs)) = cells w := by
    rw [clean d j xs,shape]
    simp [erase,cells,Function.comp_def,col]
  apply restore_tail go y w _ endEq
  rw [← List.reverse_cons]
  exact Frame.swapped r

end BitRace.Replay.Composite.ShapeTest.Power
