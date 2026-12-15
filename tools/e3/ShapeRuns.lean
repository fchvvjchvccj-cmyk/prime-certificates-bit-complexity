import tools.e3.ShapePlan

/-! 保持上一版的列、栈布局、载入和清理。额外信息只改变末态跳转。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {st : State}
abbrev Engine (S : Type) := (State × PC Cursor 2) ⊕ S

def wire (go : Bool → S) (f : State) : PC Cursor 2 → Engine S
  | .done q =>
    let out := assess f q
    match out.2 with
    | none => .inl (out.1,.enter false start)
    | some y => .inr (go y)
  | pc => .inl (f,pc)

def engine (go : Bool → S) (L : S → Cmd S) : Engine S → Cmd (Engine S)
  | .inl (f,pc) => command (act action) (wire go f) pc
  | .inr s => lift (L s)

theorem engine_connected (go : Bool → S) (f : State) :
    Connected (engine go L) (act action) (wire go f) := by
  intro r h
  cases r with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem continue_engine (go : Bool → S) {s : S}
    (r : Runs L s u a v tree) : Runs (engine go L) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [engine,h];rfl)
  | read h _ ih => exact .read (by rw [engine,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [engine,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [engine,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [engine,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [engine,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [engine,h];rfl) ih

theorem execute_path (go : Bool → S) {y : Bool} (p : TracePath st xs y j)
    (r : Runs L (go y) u (stack (tape ((reduce 0)^[j] xs)) a) v tree) :
    Runs (engine go L) (.inl (st,.enter false start)) u (stack (tape xs) a) v
      (timed (j*cost 2 (tape xs).length) tree) := by
  induction p with
  | @stop f xs y h =>
    rw [one_mul]
    apply both_runs (engine_connected go f) (q := start)
    rw [travel,wire]
    unfold rule at h
    simp only [h]
    exact continue_engine _ r
  | @next f xs y j h _ ih =>
    rw [add_mul,one_mul,add_comm, timed_add]
    apply both_runs (engine_connected go f) (q := start)
    rw [travel,wire]
    unfold rule at h
    simp only [h]
    rw [Function.iterate_succ_apply] at r
    have rest := ih r
    rw [(reduce_info xs 0).1] at rest
    exact rest


abbrev Sieve (S : Type) := Load ⊕ Engine (Exit ⊕ S)

def attach (go : Bool → S) (L : S → Cmd S) : Sieve S → Cmd (Sieve S) :=
  Frame.mirror (loader (.inl (origin,.enter false start)) (engine back (unload go (Frame.mirror L))))


theorem attach_finite [Fintype S] : Nonempty (Fintype (Sieve S)) := ⟨inferInstance⟩

theorem attached (go : Bool → S) {y : Bool} (p : TracePath origin xs y j) (w : Bits)
    (shape : tape xs = cells w) (r : Runs L (go y) u (true::w).reverse v tree) :
    Runs (attach go L) (.inl .init) u (true::w).reverse v
      (timed (Stride.bill (w.length+1) j) tree) := by
  have len : (tape xs).length = w.length := by simp [shape,cells]
  have price : Stride.bill (w.length+1) j =
      4*w.length+3+(j*cost 2 (tape xs).length + (4*w.length+2)) := by
    rw [len];unfold Stride.bill;simp;omega
  rw [price,timed_add,timed_add (j*cost 2 (tape xs).length)]
  apply Frame.swapped
  apply load
  rw [← shape]
  apply execute_path back p
  rw [show 4*w.length+2=4*w.length+1+1 by omega,timed_succ]
  refine .putB rfl ?_
  have endEq : erase (tape ((reduce 0)^[j] xs)) = cells w := by
    rw [(clean_size j xs).2,shape]
    simp [erase,cells,Function.comp_def,col]
  apply restore_tail go y w _ endEq
  rw [← List.reverse_cons]
  exact Frame.swapped r


end BitRace.Replay.Composite.ShapeTest
