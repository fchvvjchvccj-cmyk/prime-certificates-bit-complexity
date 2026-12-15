import tools.e3.ClockMark
import tools.e3.ClockTransfer
namespace BitRace.Replay.Composite.Clock
open Columns Finset

variable {w : ℕ} {Q : Type}

structure Core (Q : Type) (w : ℕ) where
  f : Rule Q w
  next : Q → Bool → Bool ⊕ Q
  initial : Q

def observe (P : Core Q w) : ℕ → Q → List (Row w) → Play
  | 0,_,_ => .leaf none
  | t+1,q,xs =>
    let y := walk P.f q xs
    let child := fun d => match P.next y.1 d with
      | .inl ok => Play.leaf (some ok)
      | .inr u => observe P t u y.2
    .ask (child false) (child true)

theorem observed (P : Core Q w) (t : ℕ) (q : Q) (xs : List (Row w)) :
    ready (observe P t q xs) t := by
  induction t generalizing q xs with
  | zero => rfl
  | succ t ih =>
    rw [observe]
    simp only [ready,Nat.add_sub_cancel]
    refine ⟨by omega,?_,?_⟩ <;> split
    all_goals first | exact ih _ _ | trivial

abbrev Head (Q : Type) (w : ℕ) := PC (Meter Q) (w+1)
def out (q : Q) (ok : Bool) : Head Q w := .done (q,0,true,ok)
def hop (g i : Digit) (v : Bool) (q : Q) : Bool ⊕ Q → Head Q w
  | .inl ok => out q ok
  | .inr a => if i.val=0 ∧ v=false then out q false else start false (before a g i)

def exitCmd (P : Core Q w) (g : Digit) (s : Meter Q) : Cmd (Head Q w) :=
  let (q,i,u,v) := s
  if u then .halt v else .toss fun d => hop g i v q (P.next q d)

def motor (P : Core Q w) (g : Digit) := table (counted P.f) (exitCmd P g)
def sweepTime (w N : ℕ) := 4*(w+1)*N+2

/-- t 是原观察深度，k 是栈上标记和有限状态共同编码的剩余趟数。 -/
theorem execute (P : Core Q w) (g : Digit) (q : Q) (xs : List (Row (w+1))) (i : Digit)
    (t k : ℕ) (eq : i.val+(g.val+1)*marks xs = k+1) (ht : k < t) :
    Runs (motor P g) (start false (before q g i)) [] (pack xs) []
      (clip (sweepTime w xs.length) (observe P t q (xs.map raw)) (k+1)) := by
  induction t generalizing k i q xs with
  | zero => omega
  | succ t ih =>
    obtain ⟨ys,j,v,H,L,E,Z⟩ := spend P.f xs q g i k eq
    let y := walk P.f q (xs.map raw)
    have le : ys.length=xs.length := by
      have a := congrArg List.length L
      rw [List.length_map,length_walk,List.length_map] at a
      exact a
    have side (d : Bool) :
        Runs (motor P g) (hop g j v y.1 (P.next y.1 d)) [] (pack ys) []
          (clip (sweepTime w xs.length) (match P.next y.1 d with
            | .inl ok => Play.leaf (some ok)
            | .inr u => observe P t u y.2) k) := by
      cases P.next y.1 d with
      | inl ok => exact .halt rfl
      | inr u =>
        rw [hop]
        cases k with
        | zero =>
          rw [ite_eq_left (Z.mpr rfl)]
          cases t <;> exact .halt rfl
        | succ k =>
          rw [ite_eq_right (fun h => Nat.succ_ne_zero _ (Z.mp h))]
          have b := ih u ys j k E (by omega)
          rw [le,L] at b
          exact b
    rw [observe]
    simp only [clip]
    unfold motor
    apply roundtrip (by omega : 0 < w+1)
    rw [H]
    exact .toss (j:=fun d => hop g j v y.1 (P.next y.1 d)) rfl (side false) (side true)

theorem launch (P : Core Q w) (g : Digit) (xs : List (Row w)) (pos : 0 < xs.length)
    (t : ℕ) (ht : (g.val+1)*xs.length ≤ t) :
    Runs (motor P g) (start false (before P.initial g 0)) [] (pack (xs.map (tag true))) []
      (clip (sweepTime w xs.length) (observe P t P.initial xs) ((g.val+1)*xs.length)) := by
  have h : 0 < (g.val+1)*xs.length := Nat.mul_pos (by omega) pos
  have a := execute P g P.initial (xs.map (tag true)) 0 t ((g.val+1)*xs.length-1)
    (by rw [init_marks,Nat.sub_add_cancel h];exact zero_add _) (by omega)
  have e : (xs.map (tag true)).map raw = xs := by
    rw [List.map_map,show raw ∘ (tag (w:=w) true) = id from rfl,List.map_id]
  rw [List.length_map,e,Nat.sub_add_cancel h] at a
  exact a

end BitRace.Replay.Composite.Clock
