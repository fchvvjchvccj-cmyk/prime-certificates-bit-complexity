import BitRace.Replay.BulkState

/-! A single physical clock for the h cancellation lanes.
Only lane zero supplies the stop bit, justified by mark_end. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Degree.Projective Replay
variable {K h N L n y : ℕ} {x : Vector h} {cs : Sheet h K} {S : Type}
  (e : Code h K) (s : Cell K ≃ Column (span K)) (d : MulDigit.Lane K ≃ Column (MulDigit.width K))
  {a b u : Bits} {tree : Tree}

abbrev GroupPC (h K : ℕ) := PC (ZMod h → Mont.State K) (width h K)

def dispatch (q : S) : GroupPC h K → GroupPC h K ⊕ S
  | .done v => if (v 0).mark then .inr q else .inl (.enter false (enter h K))
  | r => .inl r

def reduceCode (q : S) (P : S → Cmd S) : GroupPC h K ⊕ S → Cmd (GroupPC h K ⊕ S)
  | .inl r => command (advance e s d) (dispatch q) r
  | .inr y => Frame.Watch.lift (P y)

theorem joined (q : S) (P : S → Cmd S) :
    Connected (reduceCode e s d q P) (advance e s d) (dispatch q) := by
  intro r live
  cases r with
  | done v => exact (live v rfl).elim
  | _ => rfl

theorem nextRuns (q : S) {P : S → Cmd S} {p : S} (r : Runs P p u a b tree) :
    Runs (reduceCode e s d q P) (.inr p) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [reduceCode,h];rfl)
  | read h _ ih => exact .read (by rw [reduceCode,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [reduceCode,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [reduceCode,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [reduceCode,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [reduceCode,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [reduceCode,h];rfl) ih

theorem reduceAll (q : S) {P : S → Cmd S}
    (ok : View e s cs N x y n (2^(N-L)))
    (odd : Odd n) (xs : ∀ k, x k < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (limit : L≤N) (steps : 0<L)
    (r : Runs P q u (stack (path e s d cs L) a) b tree) :
    Runs (reduceCode e s d q P) (.inl (.enter false (enter h K))) u
      (stack cs a) b (timed (L*cost (width h K) N) tree) := by
  have call := series (cs:=path e s d cs) (done:=fun p => (p 0).mark)
    (N:=N) (L:=L) (i:=0) (exit:=.inr q) (q:=enter h K) (joined e s d q P)
    (fun _ => rfl) (fun _ hi => ⟨rfl,mark_end e s d ok odd xs space ns limit hi⟩)
    (fun i _ => (count e s d cs i).trans (len e s ok))
    (nextRuns e s d q r) steps
  simpa only [path,Nat.sub_zero,dispatch] using call

end BitRace.PowerClass.Parallel
