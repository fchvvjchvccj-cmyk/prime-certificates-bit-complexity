import LucasMove

/-! 从 B 栈高位开始，按列号补齐输出并写回 A。只读一列，列号受固定上界约束。 -/
namespace BitRace.EF.Criterion.LucasReturn

open BitRace.Replay Sweep
variable {K W D M : ℕ} {Q S : Type} {u a b : Bits} {tree : Tree} {P : S → Cmd S}

abbrev Index (D : ℕ) := Fin (D+1)
abbrev Pos (Q : Type) (D K W : ℕ) := LucasMove.Cursor (Q × Index D) K W

def ix (D i : ℕ) : Index D := ⟨min i D,by omega⟩

variable (f : Q → ℕ → Column K → Column W) (addr : Pos Q D K W → S) (exit : Q → S)

def read (q : Q) (i : Index D) (l : Bits) : S :=
  if h : l.length = K then
    let c := f q i.val (revCol ⟨l,h⟩)
    addr (.write (q,i) ⟨c.val.reverse,by simp [c.property]⟩)
  else addr (.read (q,i) ⟨l.take K,by simp⟩)

def write (q : Q) (i : Index D) (l : Bits) : S :=
  if h : l.length ≤ W then addr (.write (q,i) ⟨l,h⟩) else exit q

def code : Pos Q D K W → Cmd S
  | .begin _ => .halt false
  | .check (q,i) => .getB (fun o =>
      if o.getD false then read f addr q (ix D (i.val-1)) [] else exit q)
  | .read (q,i) l => .getB (fun o => read f addr q i (l.val ++ [o.getD false]))
  | .write (q,i) l => match l.val with
    | [] => .putA true (addr (.check (q,i)))
    | x::xs => .putA x (write addr exit q i xs)

variable {f addr exit}
variable (h : ∀ s, P (addr s) = code f addr exit s)
include h

private theorem feed (q : Q) (i : Index D) (l r : Bits) (hl : (l++r).length = K)
    (rest : Runs P (read f addr q i (l++r)) u a b tree) :
    Runs P (read f addr q i l) u a (r++b) (timed r.length tree) := by
  induction r generalizing l with
  | nil => simpa [timed] using rest
  | cons x xs ih =>
    have hh : l.length < K := by simp at hl; omega
    rw [read,dite_eq_right hh.ne,List.length_cons,timed_succ]
    apply Runs.getB (h (.read (q,i) _))
    simp only [List.cons_append,List.head?_cons,List.tail_cons,Option.getD_some,
      List.take_of_length_le hh.le]
    exact ih (l++[x]) (by simpa using hl) (by simpa using rest)

private theorem drain (q : Q) (i : Index D) (l : Bits) (hl : l.length ≤ W)
    (rest : Runs P (addr (.check (q,i))) u (true::(l.reverse++a)) b tree) :
    Runs P (write addr exit q i l) u a b (timed (l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [timed_succ,write,dite_eq_left hl]
    exact Runs.putA (h (.write (q,i) ⟨[],by simp⟩)) rest
  | cons x xs ih =>
    have hlen : xs.length ≤ W := by simp at hl; omega
    rw [write,dite_eq_left hl,timed_succ]
    apply Runs.putA (h (.write (q,i) ⟨x::xs,hl⟩))
    apply ih hlen
    simpa using rest

/-- 第 i 个低位块在 B 栈中反序，到 A 栈时恢复原列顺序和原位序。 -/
theorem loop (q : Q) (l : List (Column K)) (hl : l.length ≤ D)
    (rest : Runs P (exit q) u (layout (l.mapIdx (f q)) ++ a) b tree) :
    Runs P (addr (.check (q,ix D l.length))) u a (stack (Sweep.flip l) b)
      (timed ((K+W+2)*l.length+1) tree) := by
  induction l using List.reverseRecOn generalizing a with
  | nil =>
    simp [layout] at rest
    rw [List.length_nil,mul_zero,timed_succ]
    exact Runs.getB (h (.check _)) rest
  | append_singleton l c ih =>
    have hd : l.length+1 ≤ D := by simpa using hl
    have hi : (ix D (l.length+1)).val-1 = l.length := by simp [ix,min_eq_left hd]
    have hj : (ix D l.length).val = l.length := min_eq_left (by omega)
    have eq : Sweep.flip (l++[c]) = revCol c :: Sweep.flip l := by simp [Sweep.flip]
    rw [eq,List.length_append,List.length_singleton,show (K+W+2)*(l.length+1)+1 =
      (K+((W+1)+((K+W+2)*l.length+1)))+1 by ring,timed_succ]
    apply Runs.getB (h (.check _))
    simp only [stack,layout,List.append_assoc,List.cons_append,List.head?_cons,List.tail_cons,
      Option.getD_some,ite_true,hi]
    rw [timed_add]
    have cp := (revCol c).property
    conv => rhs; arg 1; rw [← cp]
    apply feed h q _ [] (revCol c).val (by simpa using cp)
    rw [List.nil_append,read,dite_eq_left cp,timed_add]
    let v := f q l.length c
    have hw : v.val.reverse.length = W := by simp [v.property]
    have aux := drain (u := u) (a := a) (b := stack (Sweep.flip l) b) h q (ix D l.length)
      v.val.reverse hw.le (tree := timed ((K+W+2)*l.length+1) tree)
    rw [hw,write,dite_eq_left hw.le] at aux
    have re : revCol (⟨(revCol c).val,cp⟩ : Column K) = c := Mont.rev_rev c
    simp only [hj,re]
    apply aux
    rw [List.reverse_reverse]
    apply ih (by omega)
    simpa [List.mapIdx_append,layout_append,layout,v] using rest

omit h in
/-- 在读回低位前直接把高位及终止位压入 A，不经 B 中转。 -/
theorem prepend (go : Index M → S) (l : Bits)
    (w : ∀ i, i < l.length → P (go (ix M (i+1))) = .putA (l[i]?.getD false) (go (ix M i)))
    (rest : Runs P (go (ix M 0)) u (l++a) b tree) :
    Runs P (go (ix M l.length)) u a b (timed l.length tree) := by
  suffices ∀ i, i ≤ l.length → ∀ a', l.take i ++ a' = l++a →
      Runs P (go (ix M i)) u a' b (timed i tree) by
    exact this l.length le_rfl _ (by simp)
  intro i hi
  induction i with
  | zero =>
    intro r e
    simp at e
    simpa [timed,e] using rest
  | succ i ih =>
    intro r e
    rw [timed_succ]
    apply Runs.putA (w i hi)
    apply ih (by omega)
    rw [List.take_add_one,List.getElem?_eq_getElem (by omega : i < l.length)] at e
    simp only [List.getElem?_eq_getElem (by omega : i < l.length),Option.getD_some]
    rw [List.append_assoc] at e
    exact e

end BitRace.EF.Criterion.LucasReturn
