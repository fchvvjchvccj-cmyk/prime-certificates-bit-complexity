import BitRace.Replay.StretchDriver

/-! A guarded variable-length subframe. Unlike the empty-stack fast
path, this checks a delimited payload using any finite binary observer
and restores the exact original stacks, including both live suffixes.
The outer terminator is physical and is counted even on malformed data. -/
namespace BitRace.PowerClass.Stretch.Sparse.Gear
open Replay Drive

inductive Gate (Q : Type) where
  | start (q : Q)
  | take (q : Q)
  | read (q : Q)
  | write (q : Q) (bit : Bool)
  | mark (q : Q)
  | turn (q : Q)
  | check (q : Q)
  | pop (q : Q)
  | copy (q : Q) (bit : Bool)
  | tag (q : Q)
  deriving Fintype

variable {Q S : Type} {f : Q → Bool → Q} {C : S → Cmd S} {ι : Gate Q → S}
  {go : Q → S} {w a b : Bits} {tree : Tree}

def code (op : Q → Bool → Q) (entry : Gate Q → S) (exit : Q → S) : Gate Q → Cmd S
  | .start q => .putB false (entry (.take q))
  | .take q => .getA fun o => entry (if o.getD false then .read q else .turn q)
  | .read q => .getA fun o => entry (.write (op q (o.getD false)) (o.getD false))
  | .write q x => .putB x (entry (.mark q))
  | .mark q => .putB true (entry (.take q))
  | .turn q => .putA false (entry (.check q))
  | .check q => .getB fun o => if o.getD false then entry (.pop q) else exit q
  | .pop q => .getB fun o => entry (.copy q (o.getD false))
  | .copy q x => .putA x (entry (.tag q))
  | .tag q => .putA true (entry (.check q))

def Connect (L : S → Cmd S) (op : Q → Bool → Q) (entry : Gate Q → S) (exit : Q → S) :=
  ∀ g, L (entry g) = code op entry exit g

theorem return_pass (h : Connect C f ι go) (q : Q) (xs ys : Bits)
    (r : Runs C (go q) w (put (xs.reverse ++ ys) a) b tree) :
    Runs C (ι (.check q)) w (put ys a) (put xs b) (timed (4*xs.length+1) tree) := by
  induction xs generalizing ys with
  | nil => exact .getB (by rw [h,code]) r
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 4*(xs.length+1)+1=4*xs.length+1+1+1+1+1 by omega,
      timed_succ,timed_succ,timed_succ,timed_succ]
    refine .getB (by rw [h,code]) ?_
    change Runs C (ι (.pop q)) w (put ys a) (x::put xs b) _
    refine .getB (by rw [h,code]) ?_
    change Runs C (ι (.copy q x)) w (put ys a) (put xs b) _
    exact .putA (by rw [h,code]) (.putA (by rw [h,code]) (ih (x::ys) r))

theorem scan_pass (h : Connect C f ι go) (q : Q) (xs ys : Bits)
    (r : Runs C (ι (.turn (xs.foldl f q))) w a (put (xs.reverse ++ ys) b) tree) :
    Runs C (ι (.take q)) w (put xs a) (put ys b) (timed (4*xs.length+1) tree) := by
  induction xs generalizing q ys with
  | nil => exact .getA (by rw [h,code]) r
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] at r
    rw [List.length_cons,show 4*(xs.length+1)+1=4*xs.length+1+1+1+1+1 by omega,
      timed_succ,timed_succ,timed_succ,timed_succ]
    refine .getA (by rw [h,code]) ?_
    change Runs C (ι (.read q)) w (x::put xs a) (put ys b) _
    refine .getA (by rw [h,code]) ?_
    change Runs C (ι (.write (f q x) x)) w (put xs a) (put ys b) _
    exact .putB (by rw [h,code]) (.putB (by rw [h,code]) (ih (f q x) (x::ys) r))

theorem cycle (h : Connect C f ι go) (q : Q) (xs : Bits)
    (r : Runs C (go (xs.foldl f q)) w (put xs a) b tree) :
    Runs C (ι (.start q)) w (put xs a) b (timed (8*xs.length+4) tree) := by
  have back := return_pass (w:=w) (a:=a) (b:=b) (tree:=tree) h (xs.foldl f q) xs.reverse []
    (by rw [List.reverse_reverse,List.append_nil];exact r)
  rw [List.length_reverse] at back
  have turn : Runs C (ι (.turn (xs.foldl f q))) w a (put xs.reverse b)
      (timed (4*xs.length+1+1) tree) := by
    rw [timed_succ]
    exact .putA (a:=a) (by rw [h,code]) back
  have forth := scan_pass (w:=w) (a:=a) (b:=b) (tree:=timed (4*xs.length+1+1) tree) h q xs [] (by rw [List.append_nil];exact turn)
  rw [← timed_add] at forth
  rw [show 8*xs.length+4=4*xs.length+1+(4*xs.length+1+1)+1 by omega,timed_succ]
  exact .putB (by rw [h,code]) forth

def program (op : Q → Bool → Q) (exit : Q → S) (L : S → Cmd S) :
    Gate Q ⊕ S → Cmd (Gate Q ⊕ S)
  | .inl g => code op Sum.inl (Sum.inr ∘ exit) g
  | .inr s => embed Sum.inr (L s)

theorem finite [Fintype Q] [Fintype S] : Nonempty (Fintype (Gate Q ⊕ S)) :=
  ⟨inferInstance⟩

theorem run (op : Q → Bool → Q) (exit : Q → S) (q : Q) (xs : Bits)
    (r : Runs C (exit (xs.foldl op q)) w (put xs a) b tree) :
    Runs (program op exit C) (.inl (.start q)) w (put xs a) b (timed (8*xs.length+4) tree) :=
  cycle (ι:=Sum.inl) (go:=Sum.inr ∘ exit) (f:=op) (fun _ => rfl) q xs
    (relocate (L:=program op exit C) Sum.inr (fun _ => rfl) r)

theorem bridge (q : Parser) (bits : Bits) : bits.foldl step q = scan q bits := by
  induction bits generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (step q x)

theorem guarded (yes no : S) (bits : Bits)
    (good : (∃ p, bits = packet p) → Runs C yes w (put bits a) b tree)
    (bad : (¬ ∃ p, bits = packet p) → Runs C no w (put bits a) b tree) :
    Runs (program step (fun q => if q=.ok then yes else no) C)
      (.inl (.start .row)) w (put bits a) b (timed (8*bits.length+4) tree) := by
  apply run
  rw [bridge]
  split
  · rename_i h
    exact good ((accepted bits).mp h)
  · rename_i h
    exact bad (mt (accepted bits).mpr h)

end BitRace.PowerClass.Stretch.Sparse.Gear
