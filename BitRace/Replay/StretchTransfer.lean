import BitRace.Replay.StretchPC

/-! The shuttle moves only unary counters around the current input row. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {Q S : Type} {u m : ℕ} {f : Map Q u m} {P : S → Cmd S}
  {ι : PC Q u m → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem fuel_push (i : ℕ) (a : Bits) : fuel i (false :: a) = fuel (i+1) a := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (List.cons false) ih

theorem scan (h : Linked P f ι go) (i : ℕ)
    (r : Runs P (ι (.tag q)) x a (fuel i b) tree) :
    Runs P (ι (.scan q)) x (fuel i (true :: a)) b (timed (2*i+1) tree) := by
  induction i generalizing b with
  | zero =>
    rw [Nat.mul_zero,timed_succ]
    exact .getA (by rw [h,code]) r
  | succ i ih =>
    rw [Nat.mul_succ,timed_succ,timed_succ]
    have s := ih (b := false :: b) (by rw [fuel_push]; exact r)
    exact .getA (by rw [h,code]) (.putB (by change P (ι (.skid q)) = _; rw [h,code]) s)

theorem undo (h : Linked P f ι go) (i : ℕ) (v : Column m)
    (r : Runs P (ι (.plus q v)) x (fuel i a) b tree) :
    Runs P (ι (.undo q v)) x a (fuel i (true :: b)) (timed (2*i+1) tree) := by
  induction i generalizing a with
  | zero =>
    rw [Nat.mul_zero,timed_succ]
    exact .getB (by rw [h,code]) r
  | succ i ih =>
    rw [Nat.mul_succ,timed_succ,timed_succ]
    have s := ih (a := false :: a) (by rw [fuel_push]; exact r)
    exact .getB (by rw [h,code]) (.putA (by change P (ι (.back q v)) = _;rw [h,code]) s)

theorem read (h : Linked P f ι go) (pre rest : Bits) (len : (pre ++ rest).length = u)
    (r : Runs P (ι (.seal (f.step q ⟨pre ++ rest,len⟩).1
      (f.step q ⟨pre ++ rest,len⟩).2)) x a b tree) :
    Runs P (ι (collect f q pre)) x (rest ++ a) b (timed rest.length tree) := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil] at len r
    rw [collect,dite_eq_left len]
    exact r
  | cons w ws ih =>
    have low : pre.length < u := by rw [List.length_append,List.length_cons] at len; omega
    have len' : (pre ++ [w] ++ ws).length = u := by simpa using len
    have rec' := ih (pre ++ [w]) len' (by simpa using r)
    rw [collect,dite_eq_right (Nat.ne_of_lt low),List.length_cons,timed_succ]
    exact .getA (by rw [h,code,value (Nat.le_of_lt low)]) rec'

theorem send (h : Linked P f ι go) (l : Bits) (len : l.length ≤ m)
    (r : Runs P (ι (.initB q)) x a (true :: (l.reverse ++ b)) tree) :
    Runs P (ι (.send q (bound m l))) x a b (timed (l.length+1) tree) := by
  induction l generalizing b with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putB (by rw [h,code,value len]) r
  | cons w ws ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putB (by rw [h,code,value len]) (ih (by rw [List.length_cons] at len; omega) r)

theorem write (h : Linked P f ι go) (mode : Option Bool) (l : Bits) (len : l.length ≤ m)
    (r : Runs P (ι (after f q mode)) x (true :: (l.reverse ++ a)) b tree) :
    Runs P (ι (.write q mode (bound m l))) x a b (timed (l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putA (by rw [h,code,value len]) r
  | cons w ws ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putA (by rw [h,code,value len]) (ih (by rw [List.length_cons] at len; omega) r)

theorem emit (h : Linked P f ι go) (mode : Option Bool) (v : Column m)
    (r : Runs P (ι (after f q mode)) x (true :: (v.val ++ a)) b tree) :
    Runs P (ι (sendA q mode v)) x a b (timed (m+1) tree) := by
  have e : v.val.reverse.length = m := by rw [List.length_reverse,v.property]
  have w := write (q:=q) (a:=a) (b:=b) (x:=x) (tree:=tree) h mode v.val.reverse (Nat.le_of_eq e)
    (by rw [List.reverse_reverse];exact r)
  rwa [e] at w

theorem copyBits (h : Linked P f ι go) (l : Bits) (len : l.length ≤ m)
    (r : Runs P (ι (.copy q)) x (true :: (l.reverse ++ a)) b tree) :
    Runs P (ι (.take q ⟨l.length,Nat.lt_succ_of_le len⟩)) x a (l ++ b)
      (timed (2*l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [timed_succ]
    exact .putA (by rw [h,code];rfl) r
  | cons w ws ih =>
    have pos : (w::ws).length ≠ 0 := Nat.succ_ne_zero _
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    have e := ih (a := w :: a) (by rw [List.length_cons] at len;omega) r
    rw [show 2*(w::ws).length+1=2*ws.length+1+1+1 by rw [List.length_cons,Nat.mul_succ],timed_succ,timed_succ]
    exact .getB (by rw [h,code,ite_eq_right pos]) (.putA (by rw [h,code];rfl) e)

end BitRace.PowerClass.Stretch
