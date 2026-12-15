import BitRace.Replay.BulkBus

/-! Build every cancellation input on the same sweep. The
projection facts are exact list equalities, not costs estimated
from an uncompiled data permutation. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Replay
variable {h K : ℕ} (e : Code h K) (s : Cell K ≃ Column (span K))

def view (j : ZMod h) (c : Column (width h K)) :=
  s ((e.symm c).1 j)

def put (cs : ZMod h → Column (span K)) :=
  e (fun j => s.symm (cs j),0,false,false)

theorem read_put (cs : ZMod h → Column (span K)) (j : ZMod h) :
    view e s j (put e s cs) = cs j := by
  simp [view,put]

def fan (j : ZMod h) (c : Column (width h K)) : Column (width h K) :=
  let r := e.symm c
  e (fun i => ((r.1 i).2.2.1,(r.1 j).2.2.1,r.2.1,r.2.2.1),0,false,false)

def layout (j : ZMod h) : Rule Unit (width h K) :=
  fun _ c => ((),fan e j c)

theorem transformed (j : ZMod h) (cs : List (Column (width h K))) :
    walk (layout e j) () cs=((),cs.map (fan e j)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [walk,layout,ih,List.map_cons]

theorem arrangement (j i : ZMod h) (N : ℕ) (x y t : Vector h) (n m r : ℕ) :
    ((rows e N x y t n m r).map (fan e j)).map (view e s i) =
      strip s N (t i) (t j) n m := by
  induction N generalizing x y t n m r with
  | zero => rfl
  | succ N ih =>
    rw [rows,List.map_cons,List.map_cons,ih,strip]
    simp only [fan,view,cell,Shift.Cyclic.cell,Equiv.symm_apply_apply,divide]

theorem move {S : Type} {P : S → Cmd S} {q : S} {u a b : Bits} {tree : Tree}
    (j : ZMod h) (cs : List (Column (width h K)))
    (run : Runs P q u (stack (cs.map (fan e j)) a) b tree) :
    Runs (Frame.Watch.table (act (layout e j)) (fun _ => q) P) (.inl (.enter false ()))
      u (stack cs a) b (timed (cost (width h K) cs.length) tree) := by
  apply Frame.Watch.execute (layout e j) (fun _ => q) () cs
  rw [transformed]
  exact run

end BitRace.PowerClass.Parallel
