import BitRace.Replay.StretchPowers

/-! A streaming sweep over a marked register file. Scan order is
low to high. A digit may defer its output by one column, and a final
digit may be flushed after the end marker. Both stack suffixes survive.
In particular the unconsumed exponent in B is not an empty-work-space
assumption. -/
namespace BitRace.PowerClass.Stretch.Sparse.Slide
open Replay

structure Rule (Q : Type) (m : ℕ) where
  step : Q → Column m → Q × Option (Column m)
  final : Q → Option (Column m)

inductive PC (Q : Type) (m : ℕ) where
  | start (q : Q)
  | scan (q : Q)
  | read (q : Q) (l : Buffer m)
  | write (q : Q) (last : Bool) (l : Buffer m)
  | turn (q : Q)
  | pop (q : Q)
  | take (q : Q) (k : Fin (m+1))
  | give (q : Q) (k : Fin (m+1)) (x : Bool)

noncomputable section
local instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype
deriving instance Fintype for PC
end

variable {Q S : Type} {m : ℕ}

def done (q : Q) (last : Bool) : PC Q m := if last then .turn q else .scan q

def issue (q : Q) (last : Bool) : Option (Column m) → PC Q m
  | none => done q last
  | some c => .write q last (BitRace.PowerClass.Stretch.bound m c.val)

def feed (F : Rule Q m) (q : Q) (l : Bits) : PC Q m :=
  if h : l.length=m then
    let v := F.step q ⟨l,h⟩
    issue v.1 false v.2
  else .read q (BitRace.PowerClass.Stretch.bound m l)

def code (F : Rule Q m) (ι : PC Q m → S) (go : Q → S) : PC Q m → Cmd S
  | .start q => .putB false (ι (.scan q))
  | .scan q => .getA fun o => ι (if o.getD false then feed F q [] else issue q true (F.final q))
  | .read q l => .getA fun o => ι (feed F q (l.val ++ [o.getD false]))
  | .write q last l => match l.val with
    | [] => .putB true (ι (done q last))
    | x::xs => .putB x (ι (.write q last (BitRace.PowerClass.Stretch.bound m xs)))
  | .turn q => .putA false (ι (.pop q))
  | .pop q => .getB fun o => if o.getD false then ι (.take q (Trim.top m)) else go q
  | .take q k => if k.val=0 then .putA true (ι (.pop q))
      else .getB fun o => ι (.give q ⟨k.val-1,Nat.lt_of_le_of_lt
        (Nat.sub_le _ _) k.isLt⟩ (o.getD false))
  | .give q k x => .putA x (ι (.take q k))

def Linked (C : S → Cmd S) (F : Rule Q m) (ι : PC Q m → S) (go : Q → S) :=
  ∀ g, C (ι g) = code F ι go g

def spool (cs : List (Column m)) (b : Bits) :=
  cs.foldl (fun t v => true::(v.val.reverse ++ t)) b

def flow (F : Rule Q m) (q : Q) : List (Column m) → Q × List (Column m)
  | [] => (q,(F.final q).toList)
  | c::cs =>
    let v := F.step q c
    let r := flow F v.1 cs
    (r.1,v.2.toList ++ r.2)

theorem spool_cons (c : Column m) (cs : List (Column m)) (b : Bits) :
    spool (c::cs) b = spool cs (true::(c.val.reverse ++ b)) := rfl

theorem spool_append (cs ds : List (Column m)) (b : Bits) :
    spool (cs ++ ds) b = spool ds (spool cs b) := by rw [spool,List.foldl_append];rfl

end BitRace.PowerClass.Stretch.Sparse.Slide

namespace BitRace.PowerClass.Stretch.Sparse.Slide
open Replay

variable {Q S : Type} {m : ℕ} {F : Rule Q m} {P : S → Cmd S}
  {ι : PC Q m → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem pull (h : Linked P F ι go) (pre rest : Bits) (len : (pre ++ rest).length = m)
    (r : Runs P (ι (issue (F.step q ⟨pre ++ rest,len⟩).1 false
      (F.step q ⟨pre ++ rest,len⟩).2)) x a b tree) :
    Runs P (ι (feed F q pre)) x (rest ++ a) b (timed rest.length tree) := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil] at len r
    rw [feed,dite_eq_left len]
    exact r
  | cons w ws ih =>
    have lt : pre.length < m := by rw [List.length_append,List.length_cons] at len;omega
    have len' : (pre ++ [w] ++ ws).length = m := by simpa using len
    have rec' := ih (pre ++ [w]) len' (by simpa using r)
    rw [feed,dite_eq_right (Nat.ne_of_lt lt),List.length_cons,timed_succ]
    exact .getA (by rw [h,code,value (Nat.le_of_lt lt)]) rec'

theorem push (h : Linked P F ι go) (last : Bool) (l : Bits) (len : l.length ≤ m)
    (r : Runs P (ι (done q last)) x a (true :: (l.reverse ++ b)) tree) :
    Runs P (ι (.write q last (BitRace.PowerClass.Stretch.bound m l))) x a b (timed (l.length+1) tree) := by
  induction l generalizing b with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putB (by rw [h,code,value len]) r
  | cons w ws ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putB (by rw [h,code,value len]) (ih (by rw [List.length_cons] at len;omega) r)

theorem optional (h : Linked P F ι go) (last : Bool) (out : Option (Column m))
    (r : Runs P (ι (done q last)) x a (spool out.toList b) tree) :
    Runs P (ι (issue q last out)) x a b (timed ((m+1)*out.toList.length) tree) := by
  cases out with
  | none => exact r
  | some c =>
    have t := push (q:=q) (b:=b) h last c.val c.property.le r
    rw [c.property] at t
    change Runs P (ι (.write q last (BitRace.PowerClass.Stretch.bound m c.val))) x a b (timed ((m+1)*1) tree)
    rw [Nat.mul_one]
    exact t

theorem one (h : Linked P F ι go) (c : Column m)
    (r : Runs P (ι (.scan (F.step q c).1)) x a (spool (F.step q c).2.toList b) tree) :
    Runs P (ι (.scan q)) x (true :: (c.val ++ a)) b
      (timed (m+((m+1)*(F.step q c).2.toList.length)+1) tree) := by
  have out := optional (q:=(F.step q c).1) h false (F.step q c).2 r
  have v := pull (q:=q) h [] c.val c.property out
  rw [c.property] at v
  rw [timed_succ,timed_add]
  exact .getA (by rw [h,code]) v

def sendCost (m i j : ℕ) := (m+1)*i+(m+1)*j+2

theorem forward (h : Linked P F ι go) (cs : List (Column m))
    (r : Runs P (ι (.pop (flow F q cs).1)) x (false::a)
      (spool (flow F q cs).2 b) tree) :
    Runs P (ι (.scan q)) x (stack cs a) b
      (timed (sendCost m cs.length (flow F q cs).2.length) tree) := by
  induction cs generalizing q b with
  | nil =>
    rw [flow] at r
    have turn : Runs P (ι (done q true)) x a (spool (F.final q).toList b) (timed 1 tree) :=
      .putA (by change P (ι (.turn q)) = _; rw [h,code]) r
    have out := optional h true (F.final q) turn
    rw [← timed_add] at out
    rw [flow,List.length_nil,sendCost,Nat.mul_zero,Nat.zero_add]
    rw [show (m+1)*(F.final q).toList.length+2=(m+1)*(F.final q).toList.length+1+1
      by omega,timed_succ]
    exact .getA (by rw [h,code]) out
  | cons c cs ih =>
    rw [flow,spool_append] at r
    have step := ih (q:=(F.step q c).1) (b:=spool (F.step q c).2.toList b) r
    have t := one (q:=q) h c step
    rw [← timed_add] at t
    rw [flow,stack_cons,List.length_cons,List.length_append]
    have bill (u v : ℕ) : sendCost m (cs.length+1) (u+v) =
        m+((m+1)*u)+1 + sendCost m cs.length v := by
      unfold sendCost
      rw [Nat.mul_succ,Nat.mul_add]
      omega
    rw [bill]
    exact t

end BitRace.PowerClass.Stretch.Sparse.Slide

namespace BitRace.PowerClass.Stretch.Sparse.Slide
open Replay

variable {Q S : Type} {m : ℕ} {F : Rule Q m} {P : S → Cmd S}
  {ι : PC Q m → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem copy (h : Linked P F ι go) (l : Bits) (len : l.length ≤ m)
    (r : Runs P (ι (.pop q)) x (true :: (l.reverse ++ a)) b tree) :
    Runs P (ι (.take q ⟨l.length,Nat.lt_succ_of_le len⟩)) x a (l ++ b)
      (timed (2*l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [timed_succ]
    exact .putA (by rw [h,code];rfl) r
  | cons w ws ih =>
    have pos : (w::ws).length ≠ 0 := Nat.succ_ne_zero _
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    have next := ih (a:=w::a) (by rw [List.length_cons] at len;omega) r
    rw [show 2*(w::ws).length+1=2*ws.length+1+1+1 by rw [List.length_cons,Nat.mul_succ],
      timed_succ,timed_succ]
    exact .getB (by rw [h,code,ite_eq_right pos]) (.putA (by rw [h,code];rfl) next)

theorem lift (h : Linked P F ι go) (c : Column m)
    (r : Runs P (ι (.pop q)) x (true :: (c.val ++ a)) b tree) :
    Runs P (ι (.pop q)) x a (true::(c.val.reverse ++ b))
      (timed (2*(m+1)) tree) := by
  have lt : c.val.reverse.length=m := by rw [List.length_reverse,c.property]
  have eq : (⟨c.val.reverse.length,Nat.lt_succ_of_le lt.le⟩ : Fin (m+1)) =
      Trim.top m := Fin.ext lt
  have save := copy (q:=q) (a:=a) (b:=b) (x:=x) (tree:=tree) h c.val.reverse lt.le
    (by rw [List.reverse_reverse];exact r)
  rw [eq,lt] at save
  rw [show 2*(m+1)=2*m+1+1 by omega,timed_succ]
  exact .getB (by rw [h,code]) save

theorem backward (h : Linked P F ι go) (ds : List (Column m))
    (r : Runs P (go q) x (stack ds a) b tree) :
    Runs P (ι (.pop q)) x (false::a) (spool ds (false::b))
      (timed (2*(m+1)*ds.length+1) tree) := by
  have step (cs : List (Column m)) (post : Bits)
      {b' : Bits} {t : Tree}
      (rs : Runs P (ι (.pop q)) x (stack cs post) b' t) :
      Runs P (ι (.pop q)) x (false::post) (spool cs b') (timed (2*(m+1)*cs.length) t) := by
    induction cs generalizing b' t with
    | nil => rw [List.length_nil,Nat.mul_zero];exact rs
    | cons c cs ih =>
      rw [stack_cons] at rs
      rw [spool_cons,List.length_cons,Nat.mul_succ,timed_add]
      exact ih (lift h c rs)
  rw [timed_add]
  exact step ds a (.getB (by rw [h,code]) r)

theorem run (h : Linked P F ι go) (cs : List (Column m))
    (r : Runs P (go (flow F q cs).1) x (stack (flow F q cs).2 a) b tree) :
    Runs P (ι (.start q)) x (stack cs a) b
      (timed ((m+1)*cs.length+3*(m+1)*(flow F q cs).2.length+4) tree) := by
  have back := backward h (flow F q cs).2 r
  have forth := forward (q:=q) (b:=false::b) h cs back
  rw [← timed_add] at forth
  have costs (i j : ℕ) :
      (m+1)*i+3*(m+1)*j+4=sendCost m i j+(2*(m+1)*j+1)+1 := by
    unfold sendCost
    ring
  rw [costs,timed_succ]
  exact .putB (by rw [h,code]) forth

theorem stage {K : ℕ} {A : Rule Q (5*K+1)} {entry : PC Q (5*K+1) → S}
    (h : Linked P A entry go) (cs ds : List (Column (5*K+1))) {next : Q}
    (eq : flow A q cs = (next,ds)) (len : ds.length=cs.length)
    (r : Runs P (go next) x (stack ds a) b tree) :
    Runs P (entry (.start q)) x (stack cs a) b (timed (Mont.cycle K cs.length) tree) := by
  have t := run (q:=q) (x:=x) (a:=a) (b:=b) (tree:=tree) h cs (by rw [eq];exact r)
  rw [eq] at t
  simp only [len] at t
  rw [show Mont.cycle K cs.length = (5*K+1+1)*cs.length+
      3*(5*K+1+1)*cs.length+4 by unfold Mont.cycle;ring]
  exact t

end BitRace.PowerClass.Stretch.Sparse.Slide
