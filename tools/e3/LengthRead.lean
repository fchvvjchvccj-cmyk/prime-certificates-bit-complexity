import tools.e3.LengthTest

/-! 在三项筛原有的读入过程中，同时记录是否全为一。两项统计共用同一遍读入。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Ternary

def full (w : Bits) := decide (w = List.replicate w.length true)
theorem full_cons (x : Bool) (w : Bits) : full (x::w) = (x && full w) := by
  cases x <;> simp [full,List.replicate_succ]

theorem decode (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit x n h ih => rw [Nat.bits_append_bit _ _ h,List.foldr_cons,ih]

theorem full_iff (hn : Odd n) : full n.bits.tail = true ↔ n = ones n.size := by
  have h := OddPlan.odd_bits (Nat.odd_iff.mp hn)
  have e : full n.bits.tail = full n.bits := by rw [h,List.tail_cons,full_cons];rfl
  rw [e,full,decide_eq_true_eq,Nat.size_eq_bits_len,← all_bits]
  constructor
  · intro eq
    exact (decode n).symm.trans ((congrArg (fun w : Bits => w.foldr Nat.bit 0) eq).trans
      (decode _))
  · exact fun eq => congrArg Nat.bits eq

inductive Intake where
  | one | head | next (c : Ternary.Count) (f : Bool) | save (x : Bool) (c : Ternary.Count) (f : Bool)
  | reject
  deriving Fintype

def input (s : Ternary.Count → Bool → S) (L : S → Cmd S) : Intake ⊕ S → Cmd (Intake ⊕ S)
  | .inl .one => .putA true (.inl .head)
  | .inl .head => .read (fun v => match v with
      | some x => .inl (.save x (tagCount x.toNat) x)
      | none => .inl .reject)
  | .inl (.next c f) => .read (fun v => match v with
      | some x => .inl (.save x (tagCount (c.val+x.toNat)) (f && x))
      | none => .inr (s c f))
  | .inl (.save x c f) => .putA x (.inl (.next c f))
  | .inl .reject => .halt false
  | .inr q => mapped Sum.inr (L q)

theorem reading (s : Ternary.Count → Bool → S) (w : Bits) (c : Ternary.Count) (f : Bool)
    (r : Runs L (s (tally c.val w) (f && full w)) [] (w.reverse++a) v tree) :
    Runs (input s L) (.inl (.next c f)) w a v (timed (2*w.length+1) tree) := by
  induction w generalizing a c f with
  | nil =>
    have eq : tally c.val []=c := by apply Fin.ext;simp [tally,tagCount];omega
    rw [eq,show full [] = true by rfl,Bool.and_true] at r
    rw [timed_succ]
    exact .read rfl (reroute (L:=L) (input s L) Sum.inr (fun _ => rfl) r)
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,← add_bit,
      full_cons,← Bool.and_assoc] at r
    rw [List.length_cons,show 2*(w.length+1)+1=2*w.length+1+1+1 by omega,
      timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih _ _ r))

theorem read_odd (s : Ternary.Count → Bool → S) (hn : Odd n) (big : 1 < n)
    (r : Runs L (s (tally 0 n.bits.tail) (full n.bits.tail)) [] n.bits.reverse [] tree) :
    Runs (input s L) (.inl .one) n.bits.tail [] [] (timed (2*n.size) tree) := by
  have original := OddPlan.odd_bits (Nat.odd_iff.mp hn)
  have head : n.bits = true :: n.bits.tail := by rw [original];rfl
  have high := Nat.lt_size.mpr (show 2^1 ≤ n by omega)
  have len := Nat.size_eq_bits_len n
  generalize hw : n.bits.tail = w at head r ⊢
  rw [head] at r len
  cases w with
  | nil => simp at len;omega
  | cons x w =>
    simp only [List.length_cons] at len
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      ← add_bit,zero_add,full_cons] at r
    rw [show 2*n.size=2*w.length+1+1+1+1 by omega,timed_succ,timed_succ,timed_succ]
    exact .putA rfl (.read rfl (.putA rfl (reading _ _ _ _ r)))

end BitRace.Replay.Composite.LengthGate
