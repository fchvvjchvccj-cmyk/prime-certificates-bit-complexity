import BitRace.Replay.StretchRevive

/-! Exact restoration on the bit machine, including unmarked internal rows.
The high suffix is tested first; the mathematical relation demands that
every discarded row really has a zero marker. -/
namespace BitRace.PowerClass.Stretch.Trim
open Replay

variable {Q S : Type} {m u : ℕ} {F : Rule Q m u} {P : S → Cmd S}
  {ι : PC Q m u → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

def Cut (rs : List (Row u)) (dest : List (Column u)) : Prop :=
  ∃ (lo : List (Row u)) (z : Column u) (hi : List (Row u)),
    rs = lo ++ (true,z) :: hi ∧ dest = lo.map Prod.snd ++ [z] ∧
    ∀ r ∈ hi, r.1 = false

theorem Cut.prepend {rs : List (Row u)} {dest : List (Column u)} (ok : Cut rs dest)
    (w : Row u) : Cut (w::rs) (w.2::dest) := by
  obtain ⟨lo,z,hi,rfl,rfl,h⟩ := ok
  exact ⟨w::lo,z,hi,rfl,rfl,h⟩

theorem sweep (h : Linked P F ι go) (lo : List (Row u)) (ds : List (Column u))
    (r : Runs P (ι (.pop q true)) x (stack (lo.map Prod.snd ++ ds) a) b tree) :
    Runs P (ι (.pop q true)) x (stack ds a) (stash lo b)
      (timed ((2*u+3)*lo.length) tree) := by
  induction lo generalizing b tree with
  | nil => rw [List.length_nil,Nat.mul_zero];exact r
  | cons w ws ih =>
    rw [List.map_cons,List.cons_append,stack_cons] at r
    rw [stash_cons,List.length_cons,Nat.mul_succ,timed_add]
    exact ih (visible h w true rfl r)

def returnCost (u N J : ℕ) := (u+2)*N+(u+1)*J+1

theorem backward (h : Linked P F ι go) {rs : List (Row u)} {ds : List (Column u)}
    (ok : Cut rs ds) (r : Runs P (go q) x (stack ds a) b tree) :
    Runs P (ι (.pop q false)) x (false::a) (stash rs (false::b))
      (timed (returnCost u rs.length ds.length) tree) := by
  obtain ⟨lo,z,hi,rfl,rfl,hid⟩ := ok
  have stop : Runs P (ι (.pop q true)) x (stack (lo.map Prod.snd ++ [z]) a) (false::b)
      (timed 1 tree) := by
    rw [show 1 = 0+1 by rfl,timed_succ]
    exact .getB (by rw [h,code]) r
  have prefixDone := sweep h lo [z] stop
  rw [stack_cons] at prefixDone
  have begin := visible (a:=false::a) h (true,z) false rfl prefixDone
  have form : returnCost u (lo ++ (true,z) :: hi).length (lo.map Prod.snd ++ [z]).length =
      (u+2)*hi.length+((2*u+3)+((2*u+3)*lo.length+1)) := by
    simp only [returnCost,List.length_append,List.length_cons,List.length_map,List.length_nil,
      Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul]
    omega
  rw [stash_append,stash_cons,form,timed_add,timed_add,timed_add]
  exact hidden h hi hid begin

def price (m u N J : ℕ) := (m+2*u+5)*N+(u+1)*J+4

theorem run (h : Linked P F ι go) {cs : List (Column m)} {ds : List (Column u)}
    (ok : Cut (trans F q cs).2 ds)
    (r : Runs P (go (trans F q cs).1) x (stack ds a) b tree) :
    Runs P (ι (.entry q)) x (stack cs a) b (timed (price m u cs.length ds.length) tree) := by
  have back := backward h ok r
  rw [trans_length] at back
  have v := forward (q:=q) (b:=false::b) h cs back
  have cost : price m u cs.length ds.length =
      ((m+u+3)*cs.length+2)+returnCost u cs.length ds.length+1 := by
    simp only [price,returnCost,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [cost,timed_succ,timed_add]
  exact .putB (by rw [h,code]) v

theorem first_cost : price 950293 81921 20 9 = 23020102 := by decide +kernel

end BitRace.PowerClass.Stretch.Trim
