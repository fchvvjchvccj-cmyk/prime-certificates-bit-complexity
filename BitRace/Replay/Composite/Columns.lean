import BitRace.ReplayRace

namespace BitRace.Replay.Composite.Columns

/-- 整栈帧，无列间分隔符。读空直接选择下一趟或退出。 -/
abbrev Row (w : ℕ) := {l : Bits // l.length = w}
abbrev Buf (w : ℕ) := {l : Bits // l.length ≤ w}
abbrev Rule (Q : Type) (w : ℕ) := Q → Row w → Q × Row w

noncomputable instance (w : ℕ) : Fintype (Buf w) :=
  (List.finite_length_le Bool w).fintype

noncomputable section
inductive PC (Q : Type) (w : ℕ)
  | rd (d : Bool) (q : Q) (l : Buf w)
  | wr (d : Bool) (q : Q) (l : Buf w)
  | done (q : Q)
  deriving Fintype
end

variable {Q : Type} {w : ℕ}

def blank (w : ℕ) : Buf w := ⟨[],Nat.zero_le _⟩

def start (d : Bool) (q : Q) : PC Q w := .rd d q (blank w)

def emitRow (d : Bool) (q : Q) (l : Bits) : PC Q w :=
  if l = [] then start d q else
    if h : l.length ≤ w then .wr d q ⟨l,h⟩ else .done q

def act (f : Rule Q w) (d : Bool) : Rule Q w :=
  if d then fun q c => (q,c) else f

def takeBit (f : Rule Q w) (d : Bool) (q : Q) (l : Bits) : PC Q w :=
  if h : l.length = w then
    let y := act f d q ⟨l,h⟩
    emitRow d y.1 y.2.val.reverse
  else if h : l.length ≤ w then .rd d q ⟨l,h⟩ else .done q

def finish (d : Bool) (q : Q) : PC Q w :=
  if d then .done q else start true q

def push (d v : Bool) (s : PC Q w) : Cmd (PC Q w) :=
  if d then .putA v s else .putB v s

def pop (d : Bool) (j : Option Bool → PC Q w) : Cmd (PC Q w) :=
  if d then .getB j else .getA j

def table (f : Rule Q w) (exit : Q → Cmd (PC Q w)) : PC Q w → Cmd (PC Q w)
  | .rd d q l => pop d fun
    | none => finish d q
    | some v => takeBit f d q (l.val ++ [v])
  | .wr d q l => push d (l.val.head?.getD false) (emitRow d q l.val.tail)
  | .done q => exit q

def pad (n : ℕ) (t : Tree) : Tree := (Tree.tick)^[n] t

theorem time (n : ℕ) (t : Tree) (c : Bits) : (pad n t).time c = t.time c + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show pad (n+1) t = Tree.tick (pad n t) from Function.iterate_succ_apply' _ _ _, Tree.time,ih,add_assoc]

variable {f : Rule Q w} {exit : Q → Cmd (PC Q w)} {d : Bool} {q : Q} {a b x : Bits} {t : Tree}

def At (f : Rule Q w) (exit : Q → Cmd (PC Q w)) (d : Bool) (s : PC Q w)
    (x a b : Bits) (t : Tree) :=
  Runs (table f exit) s x (if d then b else a) (if d then a else b) t

theorem pushed {v : Bool} {s u : PC Q w} (h : table f exit s = push d v u)
    (next : At f exit d u x a (v::b) t) : At f exit d s x a b (.tick t) := by
  cases d
  · exact Runs.putB h next
  · exact Runs.putA h next

theorem popped {s : PC Q w} {j : Option Bool → PC Q w} (h : table f exit s = pop d j)
    (next : At f exit d (j a.head?) x a.tail b t) : At f exit d s x a b (.tick t) := by
  cases d
  · exact Runs.getA h next
  · exact Runs.getB h next

theorem send (l : Bits) (hl : l.length ≤ w)
    (h : At f exit d (start d q) x a (l.reverse ++ b) t) :
    At f exit d (emitRow d q l) x a b (pad l.length t) := by
  induction l generalizing b with
  | nil => simpa [emitRow,pad] using h
  | cons v l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [emitRow,ite_eq_right (List.cons_ne_nil _ _),dite_eq_left hl,List.length_cons,
      pad,Function.iterate_succ_apply']
    exact pushed rfl (ih (by simp at hl; omega) h)

theorem receive (l r : Bits) (hr : r ≠ []) (hw : (l++r).length = w)
    (h : At f exit d (takeBit f d q (l++r)) x a b t) :
    At f exit d (.rd d q ⟨l, by simp at hw; omega⟩) x (r++a) b (pad r.length t) := by
  induction r generalizing l with
  | nil => contradiction
  | cons v r ih =>
    conv => arg 8; rw [List.length_cons,pad,Function.iterate_succ_apply']
    refine popped rfl ?_
    change At _ _ _ (takeBit f d q (l++[v])) x (r++a) b (pad r.length t)
    have he : l++v::r = (l++[v])++r := by simp
    rw [he] at hw h
    by_cases hn : r = []
    · subst r
      simpa [pad] using h
    have ht : (l++[v]).length < w := by
      rw [List.length_append] at hw
      have := List.length_pos_of_ne_nil hn
      omega
    rw [takeBit,dite_eq_right ht.ne,dite_eq_left ht.le]
    exact ih _ hn hw h

def pack (rs : List (Row w)) : Bits := rs.flatMap Subtype.val

def walk (g : Rule Q w) (q : Q) : List (Row w) → Q × List (Row w)
  | [] => (q,[])
  | r::rs =>
    let y := g q r
    let z := walk g y.1 rs
    (z.1,y.2::z.2)

theorem sweep (hw : 0 < w) (rs : List (Row w))
    (h : At f exit d (finish d (walk (act f d) q rs).1) x []
      (pack (walk (act f d) q rs).2.reverse ++ b) t) :
    At f exit d (start d q) x (pack rs) b (pad (2*w*rs.length+1) t) := by
  induction rs generalizing q b with
  | nil =>
    simp only [walk,List.reverse_nil,pack,List.flatMap_nil,List.nil_append] at h
    simp only [pack,List.flatMap_nil,List.length_nil,Nat.mul_zero]
    exact popped rfl h
  | cons r rs ih =>
    let y := act f d q r
    have hn : r.val ≠ [] := List.ne_nil_of_length_pos (by rw [r.property]; exact hw)
    have hh := ih (q := y.1) (b := y.2.val ++ b) (by
      simpa [walk,pack,List.reverse_cons,List.append_assoc,y] using h)
    have hs := send (w := w) y.2.val.reverse (by simp [y.2.property]) (by
      rw [List.reverse_reverse]; exact hh)
    rw [List.length_reverse,y.2.property] at hs
    have hr := receive (f := f) (exit := exit) (q := q) (d := d) [] r.val hn
      (by simpa using r.property) (a := pack rs) (b := b)
      (t := pad w (pad (2*w*rs.length+1) t)) (by
        rw [List.nil_append,takeBit,dite_eq_left r.property]; exact hs)
    conv at hr => arg 8; rw [r.property]
    rw [List.length_cons,show 2*w*(rs.length+1)+1 = w+(w+(2*w*rs.length+1)) by ring,
      pad,Function.iterate_add_apply,Function.iterate_add_apply]
    exact hr

theorem back (f : Rule Q w) (rs : List (Row w)) (q : Q) :
    walk (act f true) q rs = (q,rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have he : act f true q r = (q,r) := rfl
    simp only [walk,he,ih]

theorem length_walk (f : Rule Q w) (rs : List (Row w)) (q : Q) :
    (walk f q rs).2.length = rs.length := by
  induction rs generalizing q with
  | nil => rfl
  | cons r rs ih => simp [walk,ih]

/-- 可组合的真实执行前缀。回程恢复列序，下一条指令由退出状态决定。 -/
theorem roundtrip (hw : 0 < w) (rs : List (Row w))
    (h : Runs (table f exit) (.done (walk f q rs).1) x (pack (walk f q rs).2) [] t) :
    Runs (table f exit) (start false q) x (pack rs) []
      (pad (4*w*rs.length+2) t) := by
  have rev := sweep (f := f) (exit := exit) (q := (walk f q rs).1) (d := true)
    (x := x) (b := []) (t := t) hw (walk f q rs).2.reverse (by
      rw [back,List.reverse_reverse,List.append_nil]
      exact h)
  rw [List.length_reverse,length_walk] at rev
  have go := sweep (f := f) (exit := exit) (q := q) (d := false)
    (x := x) (b := []) (t := pad (2*w*rs.length+1) t) hw rs (by
      rw [List.append_nil]; exact rev)
  rw [show 4*w*rs.length+2 = (2*w*rs.length+1)+(2*w*rs.length+1) by ring,
    pad,Function.iterate_add_apply]
  exact go

/-- 不额外跳转，继续时直接执行下一次读栈，结束时交给后续指令。 -/
def resume (f : Rule Q w) (again : Q → Option Q)
    (last : Q → Cmd (PC Q w)) (q : Q) : Cmd (PC Q w) :=
  match again q with
  | none => last q
  | some u => table f last (start false u)

theorem same_cmd {S : Type} {K : S → Cmd S} {s s' : S}
    (eq : K s = K s') (h : Runs K s' x a b t) : Runs K s x a b t := by
  cases h with
  | halt h => exact .halt (eq.trans h)
  | read h next => exact .read (eq.trans h) next
  | toss h l r => exact .toss (eq.trans h) l r
  | putA h next => exact .putA (eq.trans h) next
  | getA h next => exact .getA (eq.trans h) next
  | putB h next => exact .putB (eq.trans h) next
  | getB h next => exact .getB (eq.trans h) next

/-- 轮数是证明索引，真实分支只读取有限状态。 -/
inductive Series (f : Rule Q w) (again : Q → Option Q) :
    Q → List (Row w) → ℕ → Q → List (Row w) → Prop
  | last {q rs} (stop : again (walk f q rs).1 = none) :
      Series f again q rs 1 (walk f q rs).1 (walk f q rs).2
  | next {q rs u k v ys} (go : again (walk f q rs).1 = some u)
      (tail : Series f again u (walk f q rs).2 k v ys) :
      Series f again q rs (k+1) v ys

theorem series_runs {again : Q → Option Q} {rs ys : List (Row w)} {v : Q} {k : ℕ}
    (hw : 0 < w) (seq : Series f again q rs k v ys)
    (h : Runs (table f (resume f again exit)) (.done v) x (pack ys) [] t) :
    Runs (table f (resume f again exit)) (start false q) x (pack rs) []
      (pad (k*(4*w*rs.length+2)) t) := by
  induction seq with
  | last stop =>
    rw [one_mul]
    exact roundtrip hw _ h
  | @next q rs u k v ys go tail ih =>
    rw [Nat.succ_mul,add_comm,pad,Function.iterate_add_apply]
    apply roundtrip hw
    apply same_cmd (s' := start false u)
    · rw [table,resume,go]
      rfl
    · have ht := ih h
      rw [length_walk] at ht
      exact ht

end BitRace.Replay.Composite.Columns
