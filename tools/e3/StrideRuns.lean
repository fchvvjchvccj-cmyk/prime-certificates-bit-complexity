import tools.e3.StridePlan

/-! 不读额外输入或选择带。每轮两次转栈，退出后额外一次往返清标记。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

abbrev Machine (S : Type) := (Bool × PC Cursor 2) ⊕ S

def link (go : Bool → S) (f : Bool) : PC Cursor 2 → Machine S
  | .done q =>
    let out := vote f q
    match out.2 with
    | none => .inl (out.1,.enter false start)
    | some y => .inr (go y)
  | pc => .inl (f,pc)

def loop (go : Bool → S) (L : S → Cmd S) : Machine S → Cmd (Machine S)
  | .inl (f,pc) => command (act action) (link go f) pc
  | .inr s => lift (L s)

theorem loop_connected (go : Bool → S) (f : Bool) :
    Connected (loop go L) (act action) (link go f) := by
  intro r h
  cases r with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem continue_loop (go : Bool → S) {s : S}
    (r : Runs L s u a v tree) : Runs (loop go L) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [loop,h];rfl)
  | read h _ ih => exact .read (by rw [loop,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [loop,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [loop,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [loop,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [loop,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [loop,h];rfl) ih

theorem drive (go : Bool → S) {y : Bool} (p : Path flag xs y j)
    (r : Runs L (go y) u (stack (tape ((reduce 0)^[j] xs)) a) v tree) :
    Runs (loop go L) (.inl (flag,.enter false start)) u (stack (tape xs) a) v
      (timed (j*cost 2 (tape xs).length) tree) := by
  induction p with
  | @stop f xs y h =>
    rw [one_mul]
    apply both_runs (loop_connected go f) (q := start)
    rw [travel,link]
    unfold ballot choice at h
    simp only [h]
    exact continue_loop _ r
  | @next f xs y j h _ ih =>
    rw [add_mul,one_mul,add_comm, timed_add]
    apply both_runs (loop_connected go f) (q := start)
    rw [travel,link]
    unfold ballot choice at h
    simp only [h]
    rw [Function.iterate_succ_apply] at r
    have rest := ih r
    rw [(reduce_info xs 0).1] at rest
    exact rest

def wash : Rule Bool 2 := fun y c => (y,col c.val.head! true)

theorem washed (y : Bool) (cs : List (Column 2)) : walk wash y cs = (y,erase cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [walk,wash,ih];rfl

abbrev Device (S : Type) := Machine (PC Bool 2 ⊕ S)
def entry (y : Bool) : PC Bool 2 ⊕ S := .inl (.enter false y)
def code (go : Bool → S) (L : S → Cmd S) : Device S → Cmd (Device S) :=
  loop entry (table (act wash) go L)

theorem device_finite [Fintype S] : Nonempty (Fintype (Device S)) := ⟨inferInstance⟩

theorem clean_run (go : Bool → S) {y : Bool} (p : Path false xs y j)
    (r : Runs L (go y) u (stack (erase (tape xs)) a) v tree) :
    Runs (code go L) (.inl (false,.enter false start)) u (stack (tape xs) a) v
      (timed ((j+1)*cost 2 (tape xs).length) tree) := by
  rw [add_mul,one_mul,timed_add]
  apply drive entry p
  rw [← (clean_size j xs).1]
  apply execute wash go y
  rw [washed,(clean_size j xs).2]
  exact r

end BitRace.Replay.Composite.Stride
