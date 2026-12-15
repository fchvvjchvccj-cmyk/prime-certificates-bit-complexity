import BitRace.Replay.StretchTrim

/-! The entire forward pass of the restoring transducer, down to individual bits. -/
namespace BitRace.PowerClass.Stretch.Trim
open Replay

variable {Q S : Type} {m u : ℕ} {F : Rule Q m u} {P : S → Cmd S}
  {ι : PC Q m u → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem pull (h : Linked P F ι go) (pre rest : Bits) (len : (pre ++ rest).length = m)
    (r : Runs P (ι (.send (F q ⟨pre ++ rest,len⟩).1 (F q ⟨pre ++ rest,len⟩).2.1
      (bound u (F q ⟨pre ++ rest,len⟩).2.2.val))) x a b tree) :
    Runs P (ι (receive F q pre)) x (rest ++ a) b (timed rest.length tree) := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil] at len r
    rw [receive,dite_eq_left len]
    exact r
  | cons w ws ih =>
    have lt : pre.length < m := by rw [List.length_append,List.length_cons] at len;omega
    have len' : (pre ++ [w] ++ ws).length = m := by simpa using len
    have rec' := ih (pre ++ [w]) len' (by simpa using r)
    rw [receive,dite_eq_right (Nat.ne_of_lt lt),List.length_cons,timed_succ]
    exact .getA (by rw [h,code,value (Nat.le_of_lt lt)]) rec'

theorem push (h : Linked P F ι go) (mark : Bool) (l : Bits) (len : l.length ≤ u)
    (r : Runs P (ι (.scan q)) x a (true :: mark :: (l.reverse ++ b)) tree) :
    Runs P (ι (.send q mark (bound u l))) x a b (timed (l.length+2) tree) := by
  induction l generalizing b with
  | nil =>
    rw [List.length_nil,timed_succ,timed_succ]
    exact .putB (by rw [h,code,value len]) (.putB (by rw [h,code]) r)
  | cons w ws ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putB (by rw [h,code,value len]) (ih (by rw [List.length_cons] at len;omega) r)

theorem narrow (h : Linked P F ι go) (c : Column m)
    (r : Runs P (ι (.scan (F q c).1)) x a (stamp (F q c).2 b) tree) :
    Runs P (ι (.scan q)) x (true :: (c.val ++ a)) b (timed (m+u+3) tree) := by
  have p := push (q:=(F q c).1) h (F q c).2.1 (F q c).2.2.val
    (Nat.le_of_eq (F q c).2.2.property) r
  rw [(F q c).2.2.property] at p
  have v := pull (q:=q) h [] c.val c.property p
  rw [c.property] at v
  rw [show m+u+3=m+(u+2)+1 by omega,timed_succ,timed_add]
  exact .getA (by rw [h,code]) v

theorem forward (h : Linked P F ι go) (cs : List (Column m))
    (r : Runs P (ι (.pop (trans F q cs).1 false)) x (false::a)
      (stash (trans F q cs).2 b) tree) :
    Runs P (ι (.scan q)) x (stack cs a) b (timed ((m+u+3)*cs.length+2) tree) := by
  induction cs generalizing q b with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,timed_succ,timed_succ]
    exact .getA (by rw [h,code]) (.putA (by change P (ι (.turn q)) = _;rw [h,code];rfl) r)
  | cons c cs ih =>
    rw [trans,stash_cons] at r
    have step := ih (q:=(F q c).1) (b:=stamp (F q c).2 b) r
    rw [stack_cons,List.length_cons,Nat.mul_succ,
      show (m+u+3)*cs.length+(m+u+3)+2=(m+u+3)+((m+u+3)*cs.length+2) by omega,timed_add]
    exact narrow h c step

end BitRace.PowerClass.Stretch.Trim
