import BitRace.Replay.MacClean

/-! The last digit is followed directly by a freely chosen
continuation. All other iterations reuse the same finite addresses. -/
namespace BitRace.PowerClass.Shift.Cyclic.Output
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Replay
variable {K N : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

def addr (go : Digit K → S) : State K → State K ⊕ S
  | .done q => if q.phase=.last then .inr (go q.carry) else .inl (.enter false (next q))
  | r => .inl r

def script (e : Cell K ≃ Column (span K)) (go : Digit K → S) (L : S → Cmd S) :
    State K ⊕ S → Cmd (State K ⊕ S)
  | .inl r => command (act (gate e)) (addr go) r
  | .inr s => Frame.Watch.lift (L s)

theorem joined (e : Cell K ≃ Column (span K)) (go : Digit K → S) (L : S → Cmd S) :
    Connected (script e go L) (act (gate e)) (addr go) := by
  intro i yes
  cases i with
  | done q => exact (yes q rfl).elim
  | _ => rfl

theorem resume (e : Cell K ≃ Column (span K)) (go : Digit K → S)
    {L : S → Cmd S} {s : S} (r : Runs L s u a b tree) :
    Runs (script e go L) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [script,h];rfl)
  | read h _ ih => exact .read (by rw [script,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [script,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [script,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [script,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [script,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [script,h];rfl) ih

theorem sweep (e : Cell K ≃ Column (span K)) (go : Digit K → S) {L : S → Cmd S}
    (q : Reg K) (cs : List (Column (span K)))
    (r : Runs (script e go L) (addr go (.done (walk (gate e) q cs).1))
      u (stack (walk (gate e) q cs).2 a) b tree) :
    Runs (script e go L) (.inl (.enter false q)) u (stack cs a) b
      (timed (cost (span K) cs.length) tree) := by
  apply both_runs (joined e go L) (q:=q)
  simp only [both,walk_back,Sweep.flip_flip]
  exact r

theorem zero_mark (e : Cell K ≃ Column (span K)) (N x y t : ℕ) :
    strip e N x y t (2^(N+1))=strip e N x y t 0 := by
  rw [← chop e N x y t (2^(N+1)),Nat.mod_eq_zero_of_dvd
    (pow_dvd_pow _ (Nat.le_succ N)),← collapsed]

end BitRace.PowerClass.Shift.Cyclic.Output
