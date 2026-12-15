import tools.e3.StridePort

/-! 回收全部工作位，同时把原数复原到高位在栈顶的布局。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

inductive Exit where
  | begin (y : Bool) | check (y : Bool) | bit (y : Bool) | skip (y x : Bool) | save (y x : Bool)
  deriving Fintype

def unload (go : Bool → S) (L : S → Cmd S) : Exit ⊕ S → Cmd (Exit ⊕ S)
  | .inl (.begin y) => .putB true (.inl (.check y))
  | .inl (.check y) => .getA (fun v => if v.getD false then .inl (.bit y) else .inr (go y))
  | .inl (.bit y) => .getA (fun v => .inl (.skip y (v.getD false)))
  | .inl (.skip y x) => .getA (fun _ => .inl (.save y x))
  | .inl (.save y x) => .putB x (.inl (.check y))
  | .inr x => lift (L x)

theorem leaving (go : Bool → S) {q : S}
    (r : Runs L q u a v tree) : Runs (unload go L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [unload,h];rfl)
  | read h _ ih => exact .read (by rw [unload,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [unload,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [unload,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [unload,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [unload,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [unload,h];rfl) ih

theorem restore_tail (go : Bool → S) (y : Bool) (w : Bits) (cs : List (Column 2))
    (eq : erase cs = cells w) (r : Runs L (go y) u a (w.reverse ++ v) tree) :
    Runs (unload go L) (.inl (.check y)) u (stack cs a) v (timed (4*w.length+1) tree) := by
  induction cs generalizing w v with
  | nil =>
    cases w with
    | nil => rw [timed_succ];exact .getA rfl (leaving go r)
    | cons => simp [cells,erase] at eq
  | cons c cs ih =>
    obtain ⟨x,z,rfl⟩ : ∃ x z, c = col x z := by
      obtain ⟨l,h⟩ := c
      match l with
      | [x,z] => exact ⟨x,z,rfl⟩
      | [] | [_] | _::_::_::_ => simp at h
    cases w with
    | nil => simp [cells,erase] at eq
    | cons b w =>
      simp [erase,cells,col] at eq
      obtain ⟨rfl,eq⟩ := eq
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
      rw [List.length_cons,show 4*(w.length+1)+1=4*w.length+1+1+1+1+1 by omega]
      rw [timed_succ,timed_succ,timed_succ,timed_succ]
      exact .getA rfl (.getA rfl (.getA rfl (.putB rfl (ih w eq r))))

def back (y : Bool) : Exit ⊕ S := .inl (.begin y)
abbrev Board (S : Type) := Load ⊕ Machine (Exit ⊕ S)

def wrap (go : Bool → S) (L : S → Cmd S) : Board S → Cmd (Board S) :=
  Frame.mirror (loader (.inl (false,.enter false start)) (loop back (unload go (Frame.mirror L))))

def bill (b j : ℕ) := 8*(b-1)+5+j*cost 2 (b-1)

theorem wrap_finite [Fintype S] : Nonempty (Fintype (Board S)) := ⟨inferInstance⟩

theorem wrapped (go : Bool → S) {y : Bool} (p : Path false xs y j) (w : Bits)
    (shape : tape xs = cells w) (r : Runs L (go y) u (true::w).reverse v tree) :
    Runs (wrap go L) (.inl .init) u (true::w).reverse v
      (timed (bill (w.length+1) j) tree) := by
  have len : (tape xs).length = w.length := by simp [shape,cells]
  have price : bill (w.length+1) j =
      4*w.length+3+(j*cost 2 (tape xs).length + (4*w.length+2)) := by
    rw [len];unfold bill;simp;omega
  rw [price,timed_add,timed_add (j*cost 2 (tape xs).length)]
  apply Frame.swapped
  apply load
  rw [← shape]
  apply drive back p
  rw [show 4*w.length+2=4*w.length+1+1 by omega,timed_succ]
  refine .putB rfl ?_
  have endEq : erase (tape ((reduce 0)^[j] xs)) = cells w := by
    rw [(clean_size j xs).2,shape]
    simp [erase,cells,Function.comp_def,col]
  apply restore_tail go y w _ endEq
  rw [← List.reverse_cons]
  exact Frame.swapped r

end BitRace.Replay.Composite.Stride
