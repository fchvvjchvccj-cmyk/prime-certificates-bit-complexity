import RaceFeedTrace

/-! 一次只读一列。读入、移走和写回均为题面栈指令。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

namespace Single
variable {m : ℕ} {S : Type} {P : S → Cmd S} {a b u : Bits} {tree : Replay.Tree}

def pick (addr : Buffer m → S) (exit : Column m → S) (l : Bits) : S :=
  if h : l.length=m then exit ⟨l,h⟩ else addr ⟨l.take m,by simp⟩

def read (dir : Bool) (addr : Buffer m → S) (exit : Column m → S) (l : Buffer m) :=
  LucasMove.takeBit dir (fun o => pick addr exit (l.val++[o.getD false]))

theorem gather {dir : Bool} {addr : Buffer m → S} {exit : Column m → S}
    (h : ∀ s, P (addr s)=read dir addr exit s)
    (l r : Bits) (hl : (l++r).length=m)
    (rest : runs dir P (pick addr exit (l++r)) u a b tree) :
    runs dir P (pick addr exit l) u (r++a) b (timed r.length tree) := by
  induction r generalizing l with
  | nil => simpa [timed] using rest
  | cons x xs ih =>
    have hh : l.length < m := by simp at hl;omega
    rw [pick,dite_eq_right hh.ne,List.length_cons,timed_succ]
    have s := ih (l++[x]) (by simpa using hl) (by simpa using rest)
    cases dir
    · apply Runs.getA (j:=fun o => pick addr exit ((l.take m)++[o.getD false])) (h _)
      simpa only [runs,List.take_of_length_le hh.le,List.cons_append,List.head?_cons,
        List.tail_cons,Option.getD_some,Bool.false_eq_true,ite_false] using s
    · apply Runs.getB (j:=fun o => pick addr exit ((l.take m)++[o.getD false])) (h _)
      simpa only [runs,List.take_of_length_le hh.le,List.cons_append,List.head?_cons,
        List.tail_cons,Option.getD_some,ite_true] using s

theorem take {dir : Bool} {addr : Buffer m → S} {exit : Column m → S}
    (h : ∀ s, P (addr s)=read dir addr exit s) (c : Column m)
    (rest : runs dir P (exit c) u a b tree) :
    runs dir P (pick addr exit []) u (c.val++a) b (timed m tree) := by
  have t := gather (a:=a) (b:=b) (u:=u) (tree:=tree) h [] c.val (by simpa using c.property)
  rw [List.nil_append,c.property] at t
  apply t
  rwa [pick,dite_eq_left c.property]

def write (addr : Buffer m → S) (exit : S) (l : Buffer m) : Cmd S :=
  match l.val with
  | [] => .putB true exit
  | v::vs => .putB v (addr ⟨vs.take m,by simp⟩)

theorem push {addr : Buffer m → S} {exit : S}
    (h : ∀ s, P (addr s)=write addr exit s)
    (l : Bits) (hl : l.length ≤ m)
    (rest : Runs P exit u a (true::(l.reverse++b)) tree) :
    Runs P (addr ⟨l,hl⟩) u a b (timed (l.length+1) tree) := by
  induction l generalizing b with
  | nil =>
    rw [timed_succ]
    exact Runs.putB (h _) rest
  | cons x xs ih =>
    have hs : xs.length ≤ m := by simp at hl;omega
    rw [timed_succ]
    apply Runs.putB (q:=addr ⟨xs.take m,by simp⟩) (bit:=x) (h _)
    have eq : (⟨xs.take m,by simp⟩ : Buffer m)=⟨xs,hs⟩ := Subtype.ext (List.take_of_length_le hs)
    rw [eq]
    apply ih
    simpa using rest

end Single
end BitRace.OrbitEnd.Feed
