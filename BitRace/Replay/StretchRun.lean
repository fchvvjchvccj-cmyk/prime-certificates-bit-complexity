import BitRace.Replay.StretchFinish

/-! Exact states, stack tails and clock of the width-changing transfer. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {Q S : Type} {u m : ℕ} {f : Map Q u m} {P : S → Cmd S}
  {ι : PC Q u m → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem step (h : Linked P f ι go) (c : Column u) (cs : List (Column u))
    (bs : List (Column m))
    (r : Runs P (ι (.initB (f.step q c).1)) x
      (fuel (bs.length+1) (true :: stack cs a)) (stack (rev (f.step q c).2 :: bs) b) tree) :
    Runs P (ι (.initB q)) x (fuel bs.length (true :: stack (c :: cs) a)) (stack bs b)
      (timed (4*bs.length+u+m+7) tree) := by
  let v := (f.step q c).2
  let y := (f.step q c).1
  rw [stack_cons] at r
  have w := send (q:=y) (a:=fuel (bs.length+1) (true :: stack cs a)) (b:=stack bs b)
    h v.val (Nat.le_of_eq v.property) r
  rw [v.property] at w
  have plus : Runs P (ι (.plus y v)) x (fuel bs.length (true :: stack cs a)) (stack bs b)
      (timed (m+1+1) tree) := by
    rw [timed_succ]
    exact .putA (by rw [h,code]) w
  have e := undo h bs.length v plus
  have sep : Runs P (ι (.seal y v)) x (stack cs a) (fuel bs.length (true :: stack bs b))
      (timed ((2*bs.length+1)+(m+1+1)+1) tree) := by
    rw [timed_succ,timed_add]
    exact .putA (by rw [h,code]) e
  have consume := read (q:=q) h [] c.val c.property sep
  rw [c.property] at consume
  have tag : Runs P (ι (.tag q)) x (stack (c::cs) a) (fuel bs.length (true :: stack bs b))
      (timed (u+((2*bs.length+1)+(m+1+1)+1)+1) tree) := by
    rw [stack_cons,timed_succ,timed_add]
    exact .getA (by rw [h,code]) consume
  rw [show 4*bs.length+u+m+7 =
      (2*bs.length+1)+(u+((2*bs.length+1)+(m+1+1)+1)+1)+1 by omega,
      timed_succ,timed_add]
  exact .putB (by rw [h,code]) (scan h bs.length tag)

def stateCost (u m i j : ℕ) :=
  2*j*j+(4*i+u+m+5)*j+endCost m (i+j)

theorem stateCost_step (u m i j : ℕ) :
    stateCost u m i (j+1) = (4*i+u+m+7)+stateCost u m (i+1) j := by
  unfold stateCost
  rw [show i+(j+1)=i+1+j by omega]
  simp only [Nat.mul_succ,Nat.add_mul,Nat.mul_assoc]
  omega

theorem load (h : Linked P f ι go) (cs : List (Column u)) (bs : List (Column m))
    (r : Runs P (go (expand f q cs).1) x
      (stack (recover bs ++ ((expand f q cs).2 ++ padding f (bs.length+cs.length))) a) b tree) :
    Runs P (ι (.initB q)) x (fuel bs.length (true :: stack cs a)) (stack bs b)
      (timed (stateCost u m bs.length cs.length) tree) := by
  induction cs generalizing q bs with
  | nil =>
    rw [List.length_nil,stateCost,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,
      Nat.add_zero]
    exact finish h bs r
  | cons c cs ih =>
    let v := (f.step q c).2
    let y := (f.step q c).1
    rw [List.length_cons,stateCost_step,timed_add]
    apply step h
    apply ih (q:=y) (rev v :: bs)
    rw [recover,rev_rev,List.length_cons,List.append_assoc,List.singleton_append,
      show bs.length+1+cs.length=bs.length+(cs.length+1) by omega]
    exact r

def price (u m j : ℕ) := 2*j*j+(u+4*m+11)*j+2*m+10

theorem initial (u m j : ℕ) : price u m j = stateCost u m 0 j+1+1 := by
  simp only [price,stateCost,endCost,Nat.zero_add,Nat.mul_zero,Nat.add_mul,Nat.mul_assoc]
  omega

theorem run (h : Linked P f ι go) (cs : List (Column u))
    (r : Runs P (go (expand f q cs).1) x
      (stack ((expand f q cs).2 ++ padding f cs.length) a) b tree) :
    Runs P (ι (.entry q)) x (stack cs a) b (timed (price u m cs.length) tree) := by
  have start := load (q:=q) (x:=x) (a:=a) (b:=b) (tree:=tree) h cs []
    (by rw [List.length_nil,Nat.zero_add]; exact r)
  rw [initial,timed_succ,timed_succ]
  exact .putB (by rw [h,code]) (.putA (by rw [h,code]) start)

end BitRace.PowerClass.Stretch
