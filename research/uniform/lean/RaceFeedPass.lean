import LucasMove
import RaceInlineCases

/-! 在 LucasMove 的换帧器上增加状态相关的输出。复用原光标、栈方向和时钟。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep
open LucasMove (Cursor takeBit put runs send price)

variable {m n : ℕ} {Q S : Type} {a b u : Bits} {tree : Replay.Tree} {P : S → Cmd S}

def pass (f : Q → Column m → Q × Column n) (q : Q) : List (Column m) → Q × List (Column n)
  | [] => (q,[])
  | c::cs =>
    let x := f q c
    let y := pass f x.1 cs
    (y.1,x.2::y.2)

variable (dir : Bool) (f : Q → Column m → Q × Column n)
    (addr : Cursor Q m n → S) (exit : Q → S)

def accept (q : Q) (l : Bits) : S :=
  if h : l.length = m then
    let c : Column m := ⟨l,h⟩
    addr (.write ((f q c).1) ⟨(f q c).2.val,(f q c).2.property.le⟩)
  else addr (.read q ⟨l.take m,by simp⟩)

def code : Cursor Q m n → Cmd S
  | .begin q => put dir false (addr (.check q))
  | .check q => takeBit dir (fun o => if o.getD false then accept f addr q [] else exit q)
  | .read q l => takeBit dir (fun o => accept f addr q (l.val ++ [o.getD false]))
  | .write q l => match l.val with
    | [] => put dir true (addr (.check q))
    | x::xs => put dir x (send addr q xs)

def runs (P : S → Cmd S) (s : S) (u a b : Bits) (t : Tree) :=
  if dir then Runs P s u b a t else Runs P s u a b t

variable {dir f addr exit}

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

variable (h : ∀ s, P (addr s) = code dir f addr exit s)
include h

private theorem feed (q : Q) (l r : Bits) (hl : (l++r).length = m)
    (rest : runs dir P (accept f addr q (l++r)) u a b tree) :
    runs dir P (accept f addr q l) u (r++a) b (timed r.length tree) := by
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
    (rest : runs dir P (exit ((pass f q l).1)) u a (layout (Sweep.flip ((pass f q l).2)) ++ b) tree) :
    runs dir P (addr (.check q)) u (stack l a) b
      (timed ((m+n+2)*l.length+1) tree) := by
  induction l generalizing q b with
  | nil =>
    simp [Sweep.flip,layout,pass] at rest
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
    have hh := ih ((f q c).1) (b := true::((f q c).2.val.reverse ++ b))
    have aux := drain (u := u) (a := stack cs a) (b := b) h ((f q c).1) (f q c).2.val (f q c).2.property.le
      (tree := timed ((m+n+2)*cs.length+1) tree)
    rw [send,dite_eq_left (f q c).2.property.le] at aux
    conv => rhs; arg 1; rw [← (f q c).2.property]
    apply aux
    apply hh
    simpa only [Sweep.flip,List.map_cons,List.reverse_cons,layout_append,layout,revCol,
      List.append_assoc,List.nil_append,List.cons_append,pass] using rest



theorem move (q : Q) (l : List (Column m))
    (rest : runs dir P (exit ((pass f q l).1)) u a (stack (Sweep.flip ((pass f q l).2)) b) tree) :
    runs dir P (addr (.begin q)) u (stack l a) b (timed (price m n l.length) tree) := by
  rw [price,timed_succ]
  apply putBit (h (.begin q))
  exact loop h q l rest


end BitRace.OrbitEnd.Feed
