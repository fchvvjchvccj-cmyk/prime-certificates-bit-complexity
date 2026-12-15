import BitRace.Replay.StretchTransfer

/-! The shadow counter supplies exactly the number of trailing empty columns.
Only two distinguished columns are encoded in finite control. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {Q S : Type} {u m : ℕ} {f : Map Q u m} {P : S → Cmd S}
  {ι : PC Q u m → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem copyColumn (h : Linked P f ι go) (v : Column m)
    (r : Runs P (ι (.copy q)) x (true :: (v.val.reverse ++ a)) b tree) :
    Runs P (ι (.copy q)) x a (true :: (v.val ++ b)) (timed (2*m+2) tree) := by
  have eq : (⟨v.val.length, Nat.lt_succ_of_le (Nat.le_of_eq v.property)⟩ : Fin (m+1)) =
      ⟨m,Nat.lt_succ_self _⟩ := Fin.ext v.property
  have w := copyBits h v.val (Nat.le_of_eq v.property) r
  rw [eq,v.property] at w
  rw [timed_succ]
  exact .getB (by rw [h,code]) w

theorem copy (h : Linked P f ι go) (cs ds : List (Column m))
    (r : Runs P (go q) x (stack (recover cs ++ ds) a) b tree) :
    Runs P (ι (.copy q)) x (stack ds a) (stack cs b)
      (timed ((2*m+2)*cs.length+1) tree) := by
  induction cs generalizing ds with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,timed_succ]
    exact .getB (by rw [h,code]) r
  | cons v vs ih =>
    rw [recover,List.append_assoc,List.singleton_append] at r
    have step := ih (rev v :: ds) r
    rw [stack_cons] at step
    rw [List.length_cons,Nat.mul_succ,show (2*m+2)*vs.length+(2*m+2)+1 =
        (2*m+2)+((2*m+2)*vs.length+1) by omega,timed_add,stack_cons v]
    exact copyColumn h v step

theorem padEnd (h : Linked P f ι go) (cs : List (Column m))
    (r : Runs P (ι (.copy q)) x (stack (f.zero :: f.mark :: cs) a) b tree) :
    Runs P (ι (.pad q)) x (stack cs a) (true :: b) (timed (2*(m+1)+1) tree) := by
  rw [stack_cons,stack_cons] at r
  have low := emit (q:=q) h (some false) f.zero r
  have high := emit (q:=q) h (some true) f.mark low
  rw [show 2*(m+1)=(m+1)+(m+1) by omega,timed_succ,timed_add]
  exact .getB (by rw [h,code]) high

theorem pad (h : Linked P f ι go) (i : ℕ) (cs : List (Column m))
    (r : Runs P (ι (.copy q)) x (stack (padding f i ++ cs) a) b tree) :
    Runs P (ι (.pad q)) x (stack cs a) (fuel i (true :: b))
      (timed ((m+2)*i+(2*(m+1)+1)) tree) := by
  induction i generalizing cs with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact padEnd h cs r
  | succ i ih =>
    have aux : padding f (i+1) ++ cs = padding f i ++ f.zero :: cs := by
      unfold padding
      simp only [List.cons_append]
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [aux] at r
    have step := ih (f.zero :: cs) r
    rw [stack_cons] at step
    have turn := emit (q:=q) h none f.zero step
    rw [Nat.mul_succ,show (m+2)*i+(m+2)+(2*(m+1)+1) =
      (m+1)+((m+2)*i+(2*(m+1)+1))+1 by omega,timed_succ,timed_add]
    exact .getB (by rw [h,code]) turn

def endCost (m i : ℕ) := (3*m+6)*i+2*m+8

theorem finish (h : Linked P f ι go) (bs : List (Column m))
    (r : Runs P (go q) x (stack (recover bs ++ padding f bs.length) a) b tree) :
    Runs P (ι (.initB q)) x (fuel bs.length (true :: stack (m:=u) [] a)) (stack bs b)
      (timed (endCost m bs.length) tree) := by
  have co := copy h bs (padding f bs.length) r
  have pa := pad h bs.length [] (by rw [List.append_nil];exact co)
  have form : endCost m bs.length =
      ((2*bs.length+1)+( ((m+2)*bs.length+(2*(m+1)+1))+1+1) + 1)
        + ((2*m+2)*bs.length+1) := by
    simp only [endCost,Nat.add_mul,Nat.mul_assoc]
    omega
  have beginPad : Runs P (ι (.last q)) x a (fuel bs.length (true :: stack bs b))
      (.tick (timed ((m+2)*bs.length+(2*(m+1)+1)) (timed ((2*m+2)*bs.length+1) tree))) :=
    .putA (by rw [h,code]) pa
  have point : Runs P (ι (.tag q)) x (stack (m:=u) [] a) (fuel bs.length (true :: stack bs b))
      (timed (((m+2)*bs.length+(2*(m+1)+1))+1+1) (timed ((2*m+2)*bs.length+1) tree)) := by
    rw [timed_succ,timed_succ]
    exact .getA (by rw [h,code]) beginPad
  rw [form,timed_add,timed_succ,timed_add]
  exact .putB (by rw [h,code]) (scan h bs.length point)

end BitRace.PowerClass.Stretch
