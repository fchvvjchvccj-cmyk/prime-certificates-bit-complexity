import BitRace.Replay.StretchOutput

/-! Restore a narrow frame after the batch. The forward pass puts marked
narrow symbols in reverse order on B. The return pass drops only the unmarked
high suffix, then copies every remaining digit, including internal zeros. -/
namespace BitRace.PowerClass.Stretch.Trim
open Replay

abbrev Row (u : ℕ) := Bool × Column u
abbrev Rule (Q : Type) (m u : ℕ) := Q → Column m → Q × Row u

inductive PC (Q : Type) (m u : ℕ) where
  | entry (q : Q)
  | scan (q : Q)
  | pull (q : Q) (l : Buffer m)
  | send (q : Q) (mark : Bool) (l : Buffer u)
  | tag (q : Q)
  | turn (q : Q)
  | pop (q : Q) (live : Bool)
  | flag (q : Q) (live : Bool)
  | drop (q : Q) (k : Fin u)
  | take (q : Q) (k : Fin (u+1))
  | give (q : Q) (k : Fin (u+1)) (bit : Bool)

noncomputable section
local instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype
deriving instance Fintype for PC
end

variable {Q S : Type} {m u : ℕ}

def receive (F : Rule Q m u) (q : Q) (pre : Bits) : PC Q m u :=
  if h : pre.length = m then
    let c := F q ⟨pre,h⟩
    .send c.1 c.2.1 (bound u c.2.2.val)
  else .pull q (bound m pre)

def skip (q : Q) (k : Fin (u+1)) : PC Q m u :=
  if h : k.val = 0 then .pop q false else
    .drop q ⟨k.val-1,by have := k.isLt;omega⟩

def top (u : ℕ) : Fin (u+1) := ⟨u,Nat.lt_succ_self _⟩

def code (F : Rule Q m u) (ι : PC Q m u → S) (go : Q → S) : PC Q m u → Cmd S
  | .entry q => .putB false (ι (.scan q))
  | .scan q => .getA (fun o => ι (if o.getD false then receive F q [] else .turn q))
  | .pull q l => .getA (fun o => ι (receive F q (l.val ++ [o.getD false])))
  | .send q mark l => match l.val with
    | [] => .putB mark (ι (.tag q))
    | w :: ws => .putB w (ι (.send q mark (bound u ws)))
  | .tag q => .putB true (ι (.scan q))
  | .turn q => .putA false (ι (.pop q false))
  | .pop q live => .getB (fun o => if o.getD false then ι (.flag q live) else go q)
  | .flag q live => .getB (fun o => ι (if live || o.getD false then .take q (top u)
      else skip q (top u)))
  | .drop q k => .getB (fun _ => ι (skip q ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩))
  | .take q k => if k.val = 0 then .putA true (ι (.pop q true))
      else .getB (fun o => ι (.give q ⟨k.val-1,Nat.lt_of_le_of_lt
        (Nat.sub_le _ _) k.isLt⟩ (o.getD false)))
  | .give q k w => .putA w (ι (.take q k))

def Linked (P : S → Cmd S) (F : Rule Q m u) (ι : PC Q m u → S) (go : Q → S) :=
  ∀ p, P (ι p) = code F ι go p

def stamp (r : Row u) (b : Bits) := true :: r.1 :: (r.2.val.reverse ++ b)

def stash (rs : List (Row u)) (b : Bits) : Bits :=
  rs.foldl (fun t r => stamp r t) b

theorem stash_cons (r : Row u) (rs : List (Row u)) (b : Bits) :
    stash (r::rs) b = stash rs (stamp r b) := rfl

theorem stash_append (rs ts : List (Row u)) (b : Bits) :
    stash (rs ++ ts) b = stash ts (stash rs b) := by rw [stash,List.foldl_append];rfl

def trans (F : Rule Q m u) (q : Q) : List (Column m) → Q × List (Row u)
  | [] => (q,[])
  | c :: cs =>
    let v := F q c
    let y := trans F v.1 cs
    (y.1, v.2 :: y.2)

theorem trans_length (F : Rule Q m u) (q : Q) (cs : List (Column m)) :
    (trans F q cs).2.length = cs.length := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp only [trans,List.length_cons,ih]

end BitRace.PowerClass.Stretch.Trim
