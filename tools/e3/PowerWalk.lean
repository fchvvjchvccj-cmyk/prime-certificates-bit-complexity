import tools.e3.PowerDigit

/-! 只缩减每段的活动零位，段尾与原输入完全保留。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def shrink (d t : ℕ) : Bits → Bits
  | [] => []
  | v::vs => (advanceDigit (mark d t) v).2 :: shrink d (add t v) vs

theorem weights (d : ℕ) (w : Bits) (t : ℕ) :
    (shrink d t w).length = w.length ∧
    t/radix d + weigh (shrink d t w) = (t+weigh w)/radix d := by
  induction w generalizing t with
  | nil => simp [weigh,shrink]
  | cons v vs ih =>
    have h₀ := (step d t v).2
    obtain ⟨l,h⟩ := ih (add t v)
    have wt (x : Bool) (w : Bits) : weigh (x::w) = x.toNat + weigh w := by
      cases x <;> simp [weigh,add_comm]
    rw [shrink,List.length_cons,l,List.length_cons,wt,wt]
    rw [← Nat.add_assoc t v.toNat,← show add t v = t+v.toNat from rfl,← h]
    exact ⟨rfl,by omega⟩

def down (d : ℕ) (xs : Rows) := xs.map (fun row => (shrink d 0 row.1,row.2))

theorem info (d : ℕ) (xs : Rows) :
    lens (down d xs) = (lens xs).map (·/radix d) ∧
    erase (tape (down d xs)) = erase (tape xs) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    have eq (w : Bits) (v : Bool) :
        erase (data (w,v)) = List.replicate w.length (col false true) ++ [col true true] := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.length_cons,List.replicate_succ,List.cons_append,← ih]
        rfl
    have ap (row : Row) (xs : Rows) :
        erase (tape (row::xs)) = erase (data row) ++ erase (tape xs) := by
      simp [erase,Stride.tape]
    have h := weights d w 0
    simp only [Nat.zero_div,zero_add] at h
    change weigh (shrink d 0 w) :: lens (down d ys) = weigh w / radix d :: _ ∧
      erase (tape ((shrink d 0 w,v)::down d ys)) = _
    rw [ih.1,h.2,ap,ap,ih.2,eq,eq,h.1]
    exact ⟨rfl,rfl⟩

structure Memo (d : ℕ) where
  ref : Option (Res d)
  ok : Bool
  more : Bool
  deriving Fintype

def empty (d : ℕ) : Memo d := ⟨none,true,false⟩
def note (q : Memo d) (s : Count d) : Memo d :=
  let a := q.ref.getD s.1
  ⟨some a,q.ok && decide (s.1.val=a.val),q.more || s.2⟩
def scan (q : Memo d) (gs : List ℕ) :=
  gs.foldl (fun y a => note y (mark d a)) q

abbrev Head (d : ℕ) := Memo d × Count d
def beginAt (d : ℕ) : Head d := (empty d,mark d 0)
def move (q : Head d) (b v : Bool) : Head d × Column 2 :=
  if b then ((note q.1 q.2,mark d 0),col true v)
  else
    let a := advanceDigit q.2 v
    ((q.1,a.1),col false a.2)

def pass (d : ℕ) : Rule (Head d) 2 :=
  fun q c => move q c.val.head! c.val[1]!

theorem segment (q : Memo d) (g : ℕ) (w : Bits) (tail : List (Column 2)) :
    walk (pass d) (q,mark d g) (w.map (col false) ++ tail) =
      let z := walk (pass d) (q,mark d (g+weigh w)) tail
      (z.1,(shrink d g w).map (col false) ++ z.2) := by
  induction w generalizing g with
  | nil => simp [weigh,shrink]
  | cons v w ih =>
    have h : pass d (q,mark d g) (col false v) =
        ((q,mark d (add g v)),col false (advanceDigit (mark d g) v).2) := by
      rw [← (step d g v).1];rfl
    have wt : g+weigh (v::w) = add g v+weigh w := by
      cases v <;> simp [weigh,add]; omega
    simp only [List.map_cons,List.cons_append,walk,h,shrink,wt,ih]

theorem sweep (q : Memo d) (xs : Rows) :
    walk (pass d) (q,mark d 0) (tape xs) =
      ((scan q (lens xs),mark d 0),tape (down d xs)) := by
  induction xs generalizing q with
  | nil => rfl
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    have h : pass d (q,mark d (weigh w)) (col true v) =
        ((note q (mark d (weigh w)),mark d 0),col true v) := rfl
    have ap (u : Bits) (b : Bool) (ys : Rows) :
        tape ((u,b)::ys) = u.map (col false) ++ col true b :: tape ys := by
      simp [Stride.tape,data]
    rw [ap,segment]
    simp only [zero_add,walk,h,ih]
    change (_,(shrink d 0 w).map (col false) ++ _) = (_,tape ((shrink d 0 w,v)::down d ys))
    rw [ap]
    rfl

theorem trip (d : ℕ) (xs : Rows) :
    both (act (pass d)) (beginAt d) (tape xs) =
      ((scan (empty d) (lens xs),mark d 0),tape (down d xs)) := by
  simp only [both,walk_back,Sweep.flip_flip]
  exact sweep _ _

end BitRace.Replay.Composite.ShapeTest.Power
