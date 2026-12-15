import LucasSweep

/-! 单向换帧。输入、输出采用不同列宽，去程和回程可分别计费。 -/
namespace BitRace.EF.Criterion.LucasMove

open BitRace.Replay Sweep

variable {m n : ℕ} {Q S : Type} {a b u : Bits} {tree : Tree} {P : S → Cmd S}

noncomputable section

inductive Cursor (Q : Type) (m n : ℕ) where
  | begin (q : Q)
  | check (q : Q)
  | read (q : Q) (l : Buffer m)
  | write (q : Q) (l : Buffer n)
  deriving Fintype

end

def takeBit (dir : Bool) (k : Option Bool → S) : Cmd S := if dir then .getB k else .getA k

def put (dir x : Bool) (s : S) : Cmd S := if dir then .putA x s else .putB x s

variable (dir : Bool) (f : Column m → Column n) (observe : Q → Column m → Q)
    (addr : Cursor Q m n → S) (exit : Q → S)

def accept (q : Q) (l : Bits) : S :=
  if h : l.length = m then
    let c : Column m := ⟨l,h⟩
    addr (.write (observe q c) ⟨(f c).val,(f c).property.le⟩)
  else addr (.read q ⟨l.take m,by simp⟩)

def send (q : Q) (l : Bits) :=
  if h : l.length ≤ n then addr (.write q ⟨l,h⟩) else addr (.check q)

def code : Cursor Q m n → Cmd S
  | .begin q => put dir false (addr (.check q))
  | .check q => takeBit dir (fun o => if o.getD false then accept f observe addr q [] else exit q)
  | .read q l => takeBit dir (fun o => accept f observe addr q (l.val ++ [o.getD false]))
  | .write q l => match l.val with
    | [] => put dir true (addr (.check q))
    | x::xs => put dir x (send addr q xs)

def runs (P : S → Cmd S) (s : S) (u a b : Bits) (t : Tree) :=
  if dir then Runs P s u b a t else Runs P s u a b t

variable {dir f observe addr exit}

private theorem getBit {s : S} {k : Option Bool → S} (h : P s = takeBit dir k)
    (r : runs dir P (k a.head?) u a.tail b tree) :
    runs dir P s u a b (.tick tree) := by
  cases dir
  · exact Runs.getA h r
  · exact Runs.getB h r

private theorem putBit {s j : S} {x : Bool} (h : P s = put dir x j)
    (r : runs dir P j u a (x::b) tree) :
    runs dir P s u a b (.tick tree) := by
  cases dir
  · exact Runs.putB h r
  · exact Runs.putA h r

variable (h : ∀ s, P (addr s) = code dir f observe addr exit s)
include h

private theorem feed (q : Q) (l r : Bits) (hl : (l++r).length = m)
    (rest : runs dir P (accept f observe addr q (l++r)) u a b tree) :
    runs dir P (accept f observe addr q l) u (r++a) b (timed r.length tree) := by
  induction r generalizing l with
  | nil => simpa [timed] using rest
  | cons x xs ih =>
    have hh : l.length < m := by simp at hl; omega
    rw [accept,dite_eq_right hh.ne,List.length_cons,timed_succ]
    apply getBit (h (.read q _))
    simp only [List.cons_append,List.head?_cons,List.tail_cons,Option.getD_some,
      List.take_of_length_le hh.le]
    exact ih (l++[x]) (by simpa using hl) (by simpa using rest)

private theorem drain (q : Q) (l : Bits) (hl : l.length ≤ n)
    (rest : runs dir P (addr (.check q)) u a (true::(l.reverse++b)) tree) :
    runs dir P (send addr q l) u a b (timed (l.length+1) tree) := by
  induction l generalizing b with
  | nil =>
    rw [timed_succ,send,dite_eq_left hl]
    exact putBit (h (.write q ⟨[],by simp⟩)) rest
  | cons x xs ih =>
    have hlen : xs.length ≤ n := by simp at hl; omega
    rw [send,dite_eq_left hl,timed_succ]
    apply putBit (h (.write q ⟨x::xs,hl⟩))
    apply ih hlen
    simpa using rest

private theorem loop (q : Q) (l : List (Column m))
    (rest : runs dir P (exit (l.foldl observe q)) u a (layout (Sweep.flip (l.map f)) ++ b) tree) :
    runs dir P (addr (.check q)) u (stack l a) b
      (timed ((m+n+2)*l.length+1) tree) := by
  induction l generalizing q b with
  | nil =>
    simp [Sweep.flip,layout] at rest
    rw [List.length_nil,mul_zero,timed_succ]
    exact getBit (h (.check q)) rest
  | cons c cs ih =>
    rw [List.length_cons,show (m+n+2)*(cs.length+1)+1 =
      (m+((n+1)+((m+n+2)*cs.length+1)))+1 by ring,timed_succ]
    apply getBit (h (.check q))
    simp only [stack,layout,List.append_assoc,List.cons_append,List.head?_cons,List.tail_cons,
      Option.getD_some,ite_true]
    rw [timed_add]
    conv => rhs; arg 1; rw [← c.property]
    apply feed h q [] c.val (by simpa using c.property)
    rw [List.nil_append,accept,dite_eq_left c.property,timed_add]
    have hh := ih (observe q c) (b := true::((f c).val.reverse ++ b))
    have aux := drain (u := u) (a := stack cs a) (b := b) h (observe q c) (f c).val (f c).property.le
      (tree := timed ((m+n+2)*cs.length+1) tree)
    rw [send,dite_eq_left (f c).property.le] at aux
    conv => rhs; arg 1; rw [← (f c).property]
    apply aux
    apply hh
    simpa only [Sweep.flip,List.map_cons,List.reverse_cons,layout_append,layout,revCol,
      List.append_assoc,List.nil_append,List.cons_append,List.foldl_cons] using rest

def price (m n N : ℕ) := (m+n+2)*N+2

theorem move (q : Q) (l : List (Column m))
    (rest : runs dir P (exit (l.foldl observe q)) u a (stack (Sweep.flip (l.map f)) b) tree) :
    runs dir P (addr (.begin q)) u (stack l a) b (timed (price m n l.length) tree) := by
  rw [price,timed_succ]
  apply putBit (h (.begin q))
  exact loop h q l rest

omit h in
/-- 固定段长时，s 0 是后继入口，只需 s 1 到 s m 对应的有限地址。 -/
theorem loadTape (start : S) (s : ℕ → S) (m : ℕ)
    (zero : P start = .putB false (s m))
    (ones : ∀ i, i < m → P (s (i+1)) = .putB true (s i))
    (r : Runs P (s 0) u a (LucasSweep.tape m b) tree) :
    Runs P start u a b (timed (m+1) tree) := by
  have loop (i : ℕ) (hi : i ≤ m) (l : Bits)
      (hl : List.replicate i true ++ l = LucasSweep.tape m b) :
      Runs P (s i) u a l (timed i tree) := by
    induction i generalizing l with
    | zero =>
      simp at hl
      subst l
      exact r
    | succ i ih =>
      rw [timed_succ]
      apply Runs.putB (ones i hi)
      apply ih (by omega)
      simpa [List.replicate_succ',List.append_assoc] using hl
  rw [timed_succ]
  exact Runs.putB zero (loop m le_rfl _ rfl)

end BitRace.EF.Criterion.LucasMove
