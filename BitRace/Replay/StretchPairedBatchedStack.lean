import BitRace.Replay.StretchPairedBatchedConvergent
import BitRace.Replay.StretchPairedPickup

/- Private EF-09 ScaledGear asset, not counted as new progress.
Source BitRace/Replay/StretchSlide.lean blob R0004,
lines 8 through 234 inclusive. The only change in that range is the
namespace. Unrelated imports and the later Montgomery specialization
are absent. Actual BitRace.Replay.Cmd, Tree, Runs and Trim.top are used.
The conclusion of the copied run rule is a clocked continuation for a
specified stream map. Its premises are instruction linkage and a run of
the caller after return, not a selector result or arithmetic oracle. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.EF09Sweep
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

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.EF09Sweep

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.EF09Sweep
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

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.EF09Sweep

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.EF09Sweep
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

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack.EF09Sweep

/-!
Hot-frame selector.  Both stacks have arbitrary suffixes, the input is
untouched, and a fixed table has no input-dependent program parameters.
A real Slide sweep, including both sentinels and all tags, costs 4B.

The local ledger proof separates arithmetic from execution.  Per-frame
checks compare physical control and register observations at arithmetic
boundaries, not a supplied execution tree or an assumed machine clock.
The universal removal of the remaining boundary checks, the cold loader,
the construction of A and order witnesses and whole-machine E/F are NOT
claimed by this module.  No restriction to power-of-two divisors is made.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack

open Replay Convergent BatchedConvergent

variable {w d L A R D n k B : ℕ}

abbrev Lane := Fin 32
abbrev Bank := Lane → ℕ
abbrev Digits (w : ℕ) := Lane → Block w
def width (w : ℕ) := 32*w+1
def span (w L : ℕ) := (width w+1)*L+1
abbrev Tape (w : ℕ) := List (Column (width w))

def blank : Bank := fun _ => 0
def lows (w : ℕ) (r : Bank) : Digits w := fun j => low w (r j)
def nums (r : Digits w) : Bank := fun j => (r j).val
def atLane (i : ℕ) : Lane := ⟨i%32,Nat.mod_lt _ (by decide)⟩

def numeral : Bits → ℕ
  | [] => 0
  | v::s => v.toNat+2*numeral s

theorem digit_value (j x : ℕ) (fit : x<2^j) : numeral (Pickup.field j x)=x := by
  induction j generalizing x with
  | zero =>
    exact (Nat.lt_one_iff.mp fit).symm
  | succ j ih =>
    have small : x/2<2^j := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      (by rwa [← pow_succ])
    rw [Pickup.field,numeral,ih _ small,Gearbox.splitBit]

def line (w : ℕ) : ℕ → (ℕ → ℕ) → Bits
  | 0,_ => [true]
  | j+1,v => Pickup.field w (v 0) ++ line w j (fun i => v (i+1))

theorem line_length (w j : ℕ) (v : ℕ → ℕ) : (line w j v).length=j*w+1 := by
  induction j generalizing v with
  | zero => simp [line]
  | succ j ih =>
    rw [line,List.length_append,Pickup.length,ih,Nat.succ_mul]
    omega

theorem slice_line (w j i : ℕ) (v : ℕ → ℕ) (lt : i<j) :
    ((line w j v).drop (i*w)).take w=Pickup.field w (v i) := by
  induction j generalizing i v with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero =>
      rw [Nat.zero_mul,List.drop_zero,line]
      exact List.take_left' (Pickup.length w _)
    | succ i =>
      rw [Nat.succ_mul,Nat.add_comm (i*w) w,← List.drop_drop,line,
        List.drop_left' (Pickup.length w _)]
      exact ih i (fun a => v (a+1)) (Nat.lt_of_succ_lt_succ lt)

def putCol (r : Digits w) : Column (width w) :=
  ⟨line w 32 (fun i => (r (atLane i)).val),line_length w 32 _⟩

def getCol (w : ℕ) (c : Column (width w)) : Digits w :=
  fun i => low w (numeral ((c.val.drop (i.val*w)).take w))

theorem column_roundtrip (r : Digits w) : getCol w (putCol r)=r := by
  funext i
  have h : atLane i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  apply Fin.ext
  change numeral (((line w 32 (fun a => (r (atLane a)).val)).drop (i.val*w)).take w)%2^w =
    (r i).val
  rw [slice_line w 32 i.val _ i.isLt]
  rw [h,digit_value _ _ (r i).isLt,Nat.mod_eq_of_lt (r i).isLt]

def rows (w : ℕ) : ℕ → Bank → Tape w
  | 0,_ => []
  | j+1,v => putCol (lows w v)::rows w j (fun i => v i / 2^w)

theorem row_count (w j : ℕ) (v : Bank) : (rows w j v).length=j := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => rw [rows,List.length_cons,ih]

structure Hot (w d L : ℕ) (r : Bank) : Prop where
  digits : 2 ≤ d
  room : 2*d ≤ w
  tower : 2 ≤ L
  bounded : ∀ i, r i < (2^w)^L
  positive : 0<r 1
  guard : r 1 < (2^w)^(L-1)
  residue : r 2 ≤ r 1
  cutoff : r 8 ≤ r 1

/-- This stronger invariant also bounds the trial numerator on a
rejected last step.  The exceptional first column has v=1 and p=0. -/
def Ordered (s : Pair) : Prop :=
  s.p ≤ s.q ∧ ((s.v ≤ s.p ∧ s.u ≤ s.q) ∨ (s.v=1 ∧ s.u=0 ∧ s.p=0 ∧ s.q=1))

theorem first_order (A R : ℕ) : Ordered (start A R) := ⟨Nat.zero_le _,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩

theorem trial_order {s : Pair} (hs : Ordered s) (h : Valid A R D s)
    (hr : 0<s.r) :
    Ordered (advance s) ∧ (advance s).u ≤ (advance s).q ∧ (advance s).q ≤ A := by
  have hc := Nat.div_pos h.ord hr
  have last : (advance s).u ≤ (advance s).q := by
    change s.v+s.a/s.r*s.u ≤ s.p+s.a/s.r*s.q
    rcases hs.2 with good|⟨v,u,p,q⟩
    · exact Nat.add_le_add good.1 (Nat.mul_le_mul_left _ good.2)
    rw [v,u,p,q,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
    exact hc
  have old : s.u≤s.q := by
    rcases hs.2 with good|⟨_,u,_,_⟩
    · exact good.2
    rw [u]
    exact Nat.zero_le _
  have cap : (advance s).q ≤ A :=
    (Nat.le_mul_of_pos_right _ hr).trans ((Nat.le_add_left _ _).trans_eq (determinant h))
  exact ⟨⟨BatchedConvergent.expand h hr,Or.inl ⟨old,last⟩⟩,last,cap⟩

/-- The two groups of leading words may be rescaled independently.
Consequently a finite table only needs a zero-or-one grain indicator. -/
def scale (g f : ℕ) (b : Head) : Head :=
  ⟨b.g*g,b.f*f,b.a*g,b.r*g,b.p*f,b.q*f,b.d*f,b.mat⟩

theorem scale_hi (g f : ℕ) (b : Head) :
    (scale g f b).hiA=b.hiA*g ∧ (scale g f b).hiR=b.hiR*g ∧
    (scale g f b).hiP=b.hiP*f ∧ (scale g f b).hiQ=b.hiQ*f := by
  simp only [Head.hiA,Head.hiR,Head.hiP,Head.hiQ,Head.j,Head.l,scale,
    Nat.add_mul,Nat.mul_assoc,and_self]

theorem scale_pick (g f z : ℕ) (b : Head) (hg : 0<g) :
    (scale g f b).pick z=b.pick z := by
  rw [Head.pick,Head.pick,(scale_hi g f b).1]
  change (if b.r*g=0 then z else min z (b.hiA*g/(b.r*g)))=_
  rw [Nat.mul_div_mul_right _ _ hg]
  simp only [Nat.mul_eq_zero,show g≠0 from hg.ne',or_false]

theorem scale_issue (g f z : ℕ) (b : Head) (hg : 0<g) (hf : 0<f) :
    (scale g f b).issue z=b.issue z := by
  obtain ⟨_,hr,hp,hq⟩ := scale_hi g f b
  rw [Bool.eq_iff_iff]
  simp only [Head.issue,decide_eq_true_eq,scale_pick g f z b hg,hr,hp,hq]
  change (b.pick z*(b.hiR*g)<b.a*g ∧ b.pick z<z ∧
    b.hiP*f+b.pick z*(b.hiQ*f)≤b.d*f) ↔ _
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul,
    Nat.mul_lt_mul_right hg,Nat.mul_le_mul_right_iff hf]

theorem scale_step (g f c : ℕ) (b : Head) :
    (scale g f b).next c=scale g f (b.next c) := by
  obtain ⟨_,hr,_,_⟩ := scale_hi g f b
  rw [Head.next,hr]
  simp only [scale,Head.next,Nat.sub_mul,Nat.add_mul,Nat.mul_assoc]

theorem scale_plan (g f z k : ℕ) (b : Head) (hg : 0<g) (hf : 0<f) :
    plan z k (scale g f b)=scale g f (plan z k b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [plan,plan,scale_issue g f z b hg hf,scale_pick g f z b hg,scale_step]
    have cap : (scale g f b).mat.l=b.mat.l := rfl
    rw [cap]
    by_cases st : z≤b.mat.l
    · rw [ite_eq_left st,ite_eq_left st]
    rw [ite_eq_right st,ite_eq_right st]
    by_cases ok : b.issue z=true
    · rw [ite_eq_left ok,ite_eq_left ok,ih]
    rw [ite_eq_right ok,ite_eq_right ok]

/-- Last nonzero divisor and its two neighbours. For a single digit
multiply both exact operands by the base, rather than discard low bits. -/
theorem estimate {β r x U V h : ℕ} (hr : 0<r) (hh : 0<h)
    (big : β≤V) (lo : x<β*r) (nu : U=x/h) (dn : V=r/h) :
    let c := min (β-1) (U/V)
    x/r ≤ c ∧ c ≤ x/r+1 := by
  have bound : x/r<β := (Nat.div_lt_iff_lt_mul hr).mpr lo
  have pos : 0<V := lt_of_le_of_lt (Nat.zero_le (x/r)) (bound.trans_le big)
  have above : V*h≤r := by rw [dn];exact Nat.div_mul_le_self _ _
  have below : r<(V+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (by rw [dn];omega)
  have lead : x/r*V≤U := by
    rw [nu,Nat.le_div_iff_mul_le hh,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ above).trans (Nat.div_mul_le_self _ _)
  have high : x<(x/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have lim : U < (x/r+2)*V := by
    rw [nu,Nat.div_lt_iff_lt_mul hh]
    have y := high.trans (Nat.mul_lt_mul_of_pos_left below (Nat.succ_pos (x/r)))
    rw [← Nat.mul_assoc] at y
    apply y.trans_le
    apply Nat.mul_le_mul_right
    linarith only [show x/r+1≤V from bound.trans_le big]
  have h₀ := (Nat.le_div_iff_mul_le pos).mpr lead
  have h₁ := (Nat.div_lt_iff_lt_mul pos).mpr lim
  exact ⟨le_min (Nat.le_sub_one_of_lt bound) h₀,
    (min_le_right _ _).trans (Nat.le_of_lt_succ h₁)⟩

theorem repair {x r q : ℕ} (hr : 0<r) (enough : x/r≤q) (near : q≤x/r+1) :
    q-(decide (x<q*r)).toNat=x/r ∧
    x+(decide (x<q*r)).toNat*r=q*r+x%r := by
  have e := Nat.mod_add_div x r
  rw [Nat.mul_comm r] at e
  by_cases ok : q=x/r
  · have ge : ¬ x<q*r := by rw [ok];exact not_lt_of_ge (Nat.div_mul_le_self _ _)
    rw [decide_eq_false ge,Bool.toNat_false,ok,Nat.zero_mul]
    omega
  have step : q=x/r+1 := by omega
  have lt : x<q*r := by rw [step];exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  rw [decide_eq_true lt,Bool.toNat_true,step,Nat.one_mul,Nat.add_mul,Nat.one_mul]
  refine ⟨Nat.add_sub_cancel _ _, ?_⟩
  calc
    x+r = x%r+x/r*r+r := congrArg (· + r) e.symm
    _ = x/r*r+r+x%r := by ac_rfl

/- Fixed finite control.  Marks, carry words and a pending column are all
bounded independently of the number of columns. -/

abbrev Mux := Bool × Fin 4
abbrev Small (w : ℕ) := Fin (2^w+1)
structure Tile (w : ℕ) where
  i : Small w
  j : Small w
  k : Small w
  l : Small w
  up : Bool
  deriving DecidableEq

def cap (w x : ℕ) : Small w := ⟨min x (2^w),Nat.lt_succ_of_le (min_le_right _ _)⟩

def tile (w : ℕ) (m : BatchedConvergent.Matrix) : Tile w :=
  ⟨cap w m.i,cap w m.j,cap w m.k,cap w m.l,m.up⟩

inductive Op (w : ℕ) where
  | init
  | observe (up : Bool)
  | transfer (up : Bool) (m : Tile w)
  | peel (mode : Mux) (first : Bool)
  | trial (mode : Mux) (q : Block w)
  | fix (mode : Mux) (q : Block w) (neg : Bool)
  | restore (mode : Mux) (digit : Block w)
  | mulInit (mode : Mux) (zero : Bool)
  | mul (mode : Mux) (zero : Bool)
  | commit (mode : Mux) (zero : Bool)
  | finish (up : Bool)
  deriving DecidableEq

inductive Port (w : ℕ) where
  | scan (op : Op w)
  | beginAt (mode : Mux)
  | save (mode : Mux) (digit : Block w)
  | pop (mode : Mux) (zero : Bool)
  | exit
  deriving DecidableEq

abbrev Cache (w : ℕ) := Digits (8*w+8)

structure Control (w : ℕ) where
  op : Op w
  cache : Cache w
  pending : Option (Digits w)

inductive Aux (w : ℕ) where
  | start (mode : Mux)
  | write (mode : Mux) (left : Buffer w)
  | get (mode : Mux) (zero : Bool)
  | read (mode : Mux) (seen : Buffer w)

noncomputable section
local instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype
deriving instance Fintype for Tile
deriving instance Fintype for Op
deriving instance Fintype for Port
deriving instance Fintype for Control
deriving instance Fintype for Aux
end

/-- Read 8d+1 bits, retaining the last nonzero position of the group
leader. A count saturated at 8d+1 disambiguates grain one from zero. -/
def sample (d i : ℕ) (x r : Bank) : Bank :=
  let age := min (8*d+1) (r 0+1)
  let step := fun (j k : Lane) => r j/2 + (x k/2^i%2)*2^(8*d)
  let watch := fun (k : Lane) => decide (x k/2^i%2=1)
  let a := step 1 10
  let b := step 2 11
  let c := step 3 8
  let p := step 4 12
  let q := step 5 4
  let snap := fun (old v : ℕ) (j : Lane) =>
    if watch j then v/2^(8*d+1-age) else old
  let flag := (decide (age=8*d+1)).toNat
  fun j => match j.val with
    | 0 => age
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => p
    | 5 => q
    | 6 => snap (r 6) a 10
    | 7 => snap (r 7) b 10
    | 8 => snap (r 8) c 8
    | 9 => snap (r 9) p 8
    | 10 => snap (r 10) q 8
    | 11 => if watch 10 then flag else r 11
    | 12 => if watch 8 then flag else r 12
    | _ => 0

def headTable (_d : ℕ) (r : Bank) : Head :=
  ⟨r 11,r 12,r 6,r 7,r 9,r 10,r 8,ident⟩

def chooseTile (w d : ℕ) (r : Bank) : Tile w :=
  tile w (plan (2^d) (2*2^d) (headTable d r)).mat

/-- Add a two-base bias to the signed carry before storing it. -/
def signs (m : Tile w) (x r : Bank) : Bank × Bank :=
  let β := 2^w
  let c := fun (i : Lane) => if r 0=0 then 2*β else r i
  let adjust := fun (i : Lane) (p q : ℕ) =>
    c i+2*β*(β-1)+(if m.up then p else q)-(if m.up then q else p)
  let plus := fun (i : Lane) (p : ℕ) => c i+2*β*(β-1)+p
  let a := adjust 1 (m.i.val*x 10) (m.j.val*x 11)
  let b := adjust 2 (m.l.val*x 11) (m.k.val*x 10)
  let p := plus 3 (m.i.val*x 12+m.j.val*x 4)
  let q := plus 4 (m.k.val*x 12+m.l.val*x 4)
  let v := plus 5 (m.i.val*x 13+m.j.val*x 5)
  let u := plus 6 (m.k.val*x 13+m.l.val*x 5)
  (fun j => match j.val with
     | 0 => 1 | 1 => a/β | 2 => b/β | 3 => p/β
     | 4 => q/β | 5 => v/β | 6 => u/β | _ => 0,
   fun j => match j.val with
     | 10 => a | 11 => b | 12 => p | 4 => q | 13 => v | 5 => u | _ => x j)

/-- Both x and its right shift are prepared before the comparison
finishes.  The next phase selects the correct track by final borrow. -/
def opening (w : ℕ) (first : Bool) (refill : Option (Block w)) (x r : Bank) :
    Bank × Bank :=
  let β := 2^w
  let y := match refill with
    | none => if first then x 10 else x 27
    | some a => if r 0=0 then a.val else r 7
  let u := x 11
  let den := if u=0 then r 6 else β*u+r 1
  let num := if u=0 then r 5+(if r 1=0 then 0 else β*β*y) else β*y+r 2
  (fun i => match i.val with
     | 0 => 1 | 1 => u | 2 => y | 3 => if r 0=0 then y else r 3
     | 4 => (decide (y<r 1+r 4)).toNat
     | 5 => num | 6 => den | 7 => x 31 | _ => 0,
   fun i => match i.val with
     | 31 => y | 14 => if first then 0 else x 14 | _ => x i)

def products (w : ℕ) (x r : Bank) : Bank × Bank :=
  let β := 2^w
  let t := if r 0=0 then x 14 else r 1
  let q := x 15+t*x 17+r 2
  let u := x 16+t*x 18+r 3
  (fun i => match i.val with
     | 0 => 1 | 1 => t | 2 => q/β | 3 => u/β | 4 => x 17 | 5 => x 18
     | 6 => if r 0=0 then 0 else max (r 6) (x 14)
     | 7 => (decide (x 8<q%β+r 7)).toNat | _ => 0,
   fun i => match i.val with
     | 15 => q | 16 => u | 17 => r 4 | 18 => r 5 | _ => x i)

def clearAt (i : Lane) : Bool :=
  decide (10 ≤ i.val ∧ i.val ≤ 18 ∨ i.val=27 ∨ i.val=31)

def lastRow (up : Bool) (x : Bank) : Bank :=
  fun i => if clearAt i then 0 else
    if i=6 then (if up then x 11 else 0) else
    if i=7 then (if up then 0 else x 11) else x i

def configure (r : Bank) (a b p q v u : ℕ) : Bank :=
  fun i => if i=4 then q else if i=5 then u else
    if clearAt i then
      (if i=10 then a else if i=11 then b else
        if i=12 then p else if i=13 then v else 0)
    else r i

def initWord (r : Bank) := if r 0=0 then 1 else 0

def initRegs (r x : Bank) := configure x (x 1) (x 2) 0 (initWord r) (initWord r) 0

def denom (r x : Bank) := if r 0=0 then x 8/2 else x 8

def initCache (r x : Bank) : Bank := fun i =>
  if i=0 then 1 else if i=1 then (decide (r 1≠0 ∨ x 2≠0)).toNat else
  if i=2 then (decide (r 2≠0 ∨ denom r x≠0)).toNat else 0

def localStep (d : ℕ) (r x : Bank) : Op w → Bank × Bank
  | .init => (initCache r x,initRegs r x)
  | .observe _ => (Nat.rec (motive:=fun _ => Bank) r (fun i t => sample d i x t) w,x)
  | .transfer _ m => signs m x r
  | .peel _ first => opening w first none x r
  | .restore _ digit => opening w false (some digit) x r
  | .trial _ q =>
    let β := 2^w
    let u := β*β+x 31-q.val*x 11-r 0
    (fun i => if i=0 then β-u/β else 0,fun i => if i=31 then u else x i)
  | .fix _ q neg =>
    let y := x 31+neg.toNat*x 11+r 2
    (fun i => match i.val with
       | 0 => 1 | 1 => x 14 | 2 => y/2^w | 3 => max (r 3) (y%2^w) | _ => 0,
     fun i => match i.val with
       | 31 => y | 14 => if r 0=0 then q.val else r 1 | _ => x i)
  | .mulInit _ _ =>
    (blank,fun i => match i.val with
      | 15 => x 12 | 16 => x 13 | 17 => x 4 | 18 => x 5 | _ => x i)
  | .mul _ _ => products w x r
  | .commit _ _ =>
    (blank,fun i => match i.val with
      | 10 => x 11 | 11 => x 31 | 12 => x 4 | 4 => x 15
      | 13 => x 5 | 5 => x 16 | _ => x i)
  | .finish up => (blank,lastRow up x)

def ahead (p : Op w) (before following : Digits w) : Digits w :=
  match p with
  | .peel _ first => fun i =>
      if i=27 then (if first then following 10 else following 27) else before i
  | .mul _ _ => fun i => if i=14 then following 14 else before i
  | _ => before

def fresh (p : Op w) : Control w := ⟨p,lows _ blank,none⟩

def lineStep (d : ℕ) (s : Control w) (c : Column (width w)) :
    Control w × Option (Column (width w)) :=
  let v := getCol w c
  let u := localStep d (nums s.cache) (nums v) s.op
  (⟨s.op,lows _ u.1,some (lows w u.2)⟩,s.pending.map (fun a => putCol (ahead s.op a v)))

def lineEnd (s : Control w) : Option (Column (width w)) :=
  s.pending.map (fun a => putCol (ahead s.op a (lows w blank)))

def rule (w d : ℕ) : EF09Sweep.Rule (Control w) (width w) := ⟨lineStep d,lineEnd⟩

def quotient (w : ℕ) (r : Bank) : Block w := low w (min (2^w-1) (r 5/r 6))

def returnTo (d : ℕ) (p : Op w) (r : Bank) : Port w :=
  match p with
  | .init => .scan (if r 1=0 ∨ r 2=0 then .finish true else .observe true)
  | .observe up => .scan (.transfer up (chooseTile w d r))
  | .transfer up m =>
    let out := if m.up then up else !up
    if 2^d≤m.l.val then .scan (.observe out) else .beginAt (out,3)
  | .peel mode _ =>
    if r 4=0 then .save mode (low w (r 3)) else .scan (.trial mode (quotient w r))
  | .restore mode _ => .scan (.trial mode (quotient w r))
  | .trial mode q => .scan (.fix mode (low w (q.val-r 0)) (decide (0<r 0)))
  | .fix mode _ _ => .pop mode (decide (r 3=0))
  | .mulInit mode zero => .scan (.mul mode zero)
  | .mul mode zero =>
    if 0<r 6 then .scan (.mul mode zero) else
    if r 7=0 then .scan (.commit mode zero) else .scan (.finish mode.1)
  | .commit mode zero =>
    if zero then .scan (.finish (!mode.1)) else
    if mode.2.val≤1 then .scan (.observe (!mode.1))
    else .beginAt (!mode.1,⟨mode.2.val-1,by have := mode.2.isLt;omega⟩)
  | .finish _ => .exit

def depart (d : ℕ) (s : Control w) : Port w := returnTo d s.op (nums s.cache)

/- Physical addresses. All state transitions, including both marker
pops, are next addresses of actual Cmd instructions. -/

abbrev FramePC (w : ℕ) := EF09Sweep.PC (Control w) (width w)
abbrev Site (w : ℕ) := FramePC w ⊕ Aux w

variable {S : Type} {P : S → Cmd S} {ι : Site w → S} {exit : S}
  {x a b : Bits} {tree : Tree}

def frameAt (ι : Site w → S) (t : FramePC w) : S := ι (.inl t)
def station (ι : Site w → S) (exit : S) : Port w → S
  | .scan p => frameAt ι (.start (fresh p))
  | .beginAt mode => ι (.inr (.start mode))
  | .save mode digit => ι (.inr (.write mode (bound w (Pickup.field w digit.val).reverse)))
  | .pop mode zero => ι (.inr (.get mode zero))
  | .exit => exit

def collecting (ι : Site w → S) (exit : S) (mode : Mux) (l : Bits) :=
  if l.length=w then station ι exit (.scan (.restore mode (low w (numeral l))))
  else ι (.inr (.read mode (bound w l)))

def auxCode (ι : Site w → S) (exit : S) : Aux w → Cmd S
  | .start mode => .putB false (station ι exit (.scan (.peel mode true)))
  | .write mode l => match l.val with
    | [] => .putB true (station ι exit (.scan (.peel mode false)))
    | c::cs => .putB c (ι (.inr (.write mode (bound w cs))))
  | .get mode zero => .getB fun o =>
      if o.getD false then collecting ι exit mode []
      else station ι exit (.scan (.mulInit mode zero))
  | .read mode l => .getB fun o => collecting ι exit mode (l.val++[o.getD false])

def instr (d : ℕ) (ι : Site w → S) (exit : S) : Site w → Cmd S
  | .inl pc => EF09Sweep.code (rule w d) (frameAt ι) (fun q => station ι exit (depart d q)) pc
  | .inr p => auxCode ι exit p

def Linked (d : ℕ) (P : S → Cmd S) (ι : Site w → S) (exit : S) :=
  ∀ p, P (ι p)=instr d ι exit p

def program (w d : ℕ) (P : S → Cmd S) (exit : S) :
    Site w ⊕ S → Cmd (Site w ⊕ S)
  | .inl r => instr d Sum.inl (.inr exit) r
  | .inr s => embed Sum.inr (P s)

theorem controller (w d : ℕ) (P : S → Cmd S) (exit : S) :
    Linked d (program w d P exit) Sum.inl (.inr exit) := fun _ => rfl

theorem finiteSite (w : ℕ) [Fintype S] : Nonempty (Fintype (Site w ⊕ S)) :=
  ⟨inferInstance⟩

theorem lift (w d : ℕ) (exit : S) {s : S} (r : Runs P s x a b tree) :
    Runs (program w d P exit) (.inr s) x a b tree := by
  induction r with
  | halt h => exact .halt (by rw [program,h];rfl)
  | read h _ ih => exact .read (by rw [program,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [program,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [program,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [program,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [program,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [program,h];rfl) ih

theorem save_bits (h : Linked d P ι exit) (mode : Mux) (l : Bits) (le : l.length≤w)
    (r : Runs P (station ι exit (.scan (.peel mode false))) x a
      (true::(l.reverse++b)) tree) :
    Runs P (ι (.inr (.write mode (bound w l)))) x a b (timed (l.length+1) tree) := by
  induction l generalizing b with
  | nil =>
    rw [List.length_nil,timed_succ]
    exact .putB (by rw [h,instr,auxCode,value le]) r
  | cons v vs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,timed_succ]
    exact .putB (by rw [h,instr,auxCode,value le])
      (ih (b:=v::b) (by rw [List.length_cons] at le;omega) r)

theorem restore_bits (h : Linked d P ι exit) (mode : Mux) (pre rest : Bits)
    (len : (pre++rest).length=w)
    (r : Runs P (station ι exit (.scan (.restore mode (low w (numeral (pre++rest))))))
      x a b tree) :
    Runs P (collecting ι exit mode pre) x a (rest++b) (timed rest.length tree) := by
  induction rest generalizing pre with
  | nil =>
    rw [List.append_nil] at len r
    rw [collecting,ite_eq_left len]
    exact r
  | cons v vs ih =>
    have p : pre.length<w := by rw [List.length_append,List.length_cons] at len;omega
    have tail := ih (pre++[v]) (by simpa using len) (by simpa using r)
    rw [collecting,ite_eq_right p.ne,List.length_cons,timed_succ]
    exact .getB (by rw [h,instr,auxCode,value p.le]) tail

theorem push_digit (h : Linked d P ι exit) (mode : Mux) (v : Block w)
    (r : Runs P (station ι exit (.scan (.peel mode false))) x a
      (true::(Pickup.field w v.val++b)) tree) :
    Runs P (station ι exit (.save mode v)) x a b (timed (w+1) tree) := by
  have len : (Pickup.field w v.val).reverse.length=w := by rw [List.length_reverse,Pickup.length]
  have saved := save_bits (x:=x) (a:=a) (b:=b) (tree:=tree) h mode _ len.le
    (by rw [List.reverse_reverse];exact r)
  rw [len] at saved
  exact saved

theorem pop_digit (h : Linked d P ι exit) (mode : Mux) (zero : Bool) (v : Block w)
    (r : Runs P (station ι exit (.scan (.restore mode v))) x a b tree) :
    Runs P (station ι exit (.pop mode zero)) x a (true::(Pickup.field w v.val++b))
      (timed (w+1) tree) := by
  have eq : low w (numeral (Pickup.field w v.val))=v := by
    rw [digit_value _ _ v.isLt]
    exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have back := restore_bits (x:=x) (a:=a) (b:=b) (tree:=tree) h mode []
    (Pickup.field w v.val) (Pickup.length w _) (by rw [List.nil_append,eq];exact r)
  rw [Pickup.length] at back
  rw [timed_succ]
  exact .getB (by rw [station,h,instr,auxCode]) back

theorem flow_length (d : ℕ) (cs : Tape w) (q : Control w) :
    (EF09Sweep.flow (rule w d) q cs).2.length=cs.length+q.pending.toList.length := by
  induction cs generalizing q with
  | nil =>
    cases q with
    | mk op r pending =>
      cases pending <;> rfl
  | cons c cs ih =>
    rw [EF09Sweep.flow,List.length_append,ih,List.length_cons]
    cases q with
    | mk op r pending =>
      cases pending with
      | none =>
        change 0+(cs.length+1)=cs.length+1+0
        omega
      | some v =>
        change 1+(cs.length+1)=cs.length+1+1
        omega

def swept (d : ℕ) (p : Op w) (cs : Tape w) :=
  let y := EF09Sweep.flow (rule w d) (fresh p) cs
  (depart d y.1,y.2)

theorem swept_length (d : ℕ) (p : Op w) (cs : Tape w) :
    (swept d p cs).2.length=cs.length := flow_length d cs (fresh p)

theorem sweep (h : Linked d P ι exit) (p : Op w) (cs : Tape w)
    (r : Runs P (station ι exit (swept d p cs).1) x (stack (swept d p cs).2 a) b tree) :
    Runs P (station ι exit (.scan p)) x (stack cs a) b (timed (4*span w cs.length) tree) := by
  have link : EF09Sweep.Linked P (rule w d) (frameAt ι)
      (fun q => station ι exit (depart d q)) := fun pc => h (.inl pc)
  have seen := EF09Sweep.run (q:=fresh p) link cs r
  have eq : (EF09Sweep.flow (rule w d) (fresh p) cs).2.length=cs.length :=
    swept_length d p cs
  rw [eq] at seen
  have bill : 4*span w cs.length=(width w+1)*cs.length+3*(width w+1)*cs.length+4 := by
    unfold span
    ring
  rw [bill]
  exact seen

/- Shadow interpreter at the boundaries of true physical sweeps.
    No oracle or fuel counter is present in program. -/

inductive Beat where
  | turn
  | arm
  | put
  | take
  | disarm
  deriving DecidableEq

def Beat.fee (w B : ℕ) : Beat → ℕ
  | .turn => 4*B
  | .arm => 1
  | .put => w+1
  | .take => w+1
  | .disarm => 1

abbrev Pile (w : ℕ) := Option (List (Block w))

def piled (w : ℕ) : List (Block w) → Bits → Bits
  | [],b => false::b
  | v::vs,b => true::(Pickup.field w v.val ++ piled w vs b)

def cover (s : Pile w) (b : Bits) : Bits :=
  match s with
  | none => b
  | some vs => piled w vs b

structure Snap (w : ℕ) where
  pc : Port w
  cs : Tape w
  held : Pile w

def pulse (d : ℕ) (s : Snap w) : Option Beat × Snap w :=
  match s.pc,s.held with
  | .scan p,y =>
    let r := swept d p s.cs
    (some .turn,⟨r.1,r.2,y⟩)
  | .beginAt mode,none => (some .arm,⟨.scan (.peel mode true),s.cs,some []⟩)
  | .save mode v,some vs =>
    (some .put,⟨.scan (.peel mode false),s.cs,some (v::vs)⟩)
  | .pop mode zero,some [] =>
    (some .disarm,⟨.scan (.mulInit mode zero),s.cs,none⟩)
  | .pop mode _,some (v::vs) =>
    (some .take,⟨.scan (.restore mode v),s.cs,some vs⟩)
  | _,_ => (none,s)

theorem pulse_length (d : ℕ) (s : Snap w) :
    (pulse d s).2.cs.length=s.cs.length := by
  unfold pulse
  split
  · exact swept_length _ _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

def Point (P : S → Cmd S) (ι : Site w → S) (exit : S) (s : Snap w)
    (x a b : Bits) (tree : Tree) :=
  Runs P (station ι exit s.pc) x (stack s.cs a) (cover s.held b) tree

theorem pulse_run (h : Linked d P ι exit) (s : Snap w) (u : Beat)
    (ok : (pulse d s).1=some u)
    (r : Point P ι exit (pulse d s).2 x a b tree) :
    Point P ι exit s x a b (timed (u.fee w (span w s.cs.length)) tree) := by
  rcases s with ⟨pc,cs,v⟩
  cases pc with
  | scan p =>
    change some Beat.turn=some u at ok
    obtain rfl := Option.some.inj ok
    exact sweep (b:=cover v b) h p cs r
  | beginAt mode =>
    cases v with
    | some vs => cases ok
    | none =>
      change some Beat.arm=some u at ok
      obtain rfl := Option.some.inj ok
      change Runs P (ι (.inr (.start mode))) x (stack cs a) b (.tick tree)
      exact Runs.putB (bit:=false) (q:=station ι exit (.scan (.peel mode true)))
        (h (.inr (.start mode))) r
  | save mode v₀ =>
    cases v with
    | none => cases ok
    | some vs =>
      change some Beat.put=some u at ok
      obtain rfl := Option.some.inj ok
      exact push_digit (b:=piled w vs b) h mode v₀ r
  | pop mode zero =>
    cases v with
    | none => cases ok
    | some vs =>
      cases vs with
      | nil =>
        change some Beat.disarm=some u at ok
        obtain rfl := Option.some.inj ok
        change Runs P (ι (.inr (.get mode zero))) x (stack cs a) (false::b) (.tick tree)
        exact Runs.getB (j:=fun o => if o.getD false then collecting ι exit mode []
            else station ι exit (.scan (.mulInit mode zero)))
          (h (.inr (.get mode zero))) r
      | cons v₀ tail =>
        change some Beat.take=some u at ok
        obtain rfl := Option.some.inj ok
        exact pop_digit (b:=piled w tail b) h mode zero v₀ r
  | exit => cases ok

def play (d : ℕ) : List Beat → Snap w → Snap w
  | [],s => s
  | _::us,s => play d us (pulse d s).2

def fits (d : ℕ) : List Beat → Snap w → Bool
  | [],_ => true
  | u::us,s => decide ((pulse d s).1=some u) && fits d us (pulse d s).2

def fee (w B : ℕ) : List Beat → ℕ
  | [] => 0
  | u::us => u.fee w B + fee w B us

theorem play_length (d : ℕ) (us : List Beat) (s : Snap w) :
    (play d us s).cs.length=s.cs.length := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => rw [play,ih,pulse_length]

theorem play_run (h : Linked d P ι exit) (us : List Beat) (s : Snap w)
    (ok : fits d us s=true) (r : Point P ι exit (play d us s) x a b tree) :
    Point P ι exit s x a b (timed (fee w (span w s.cs.length) us) tree) := by
  induction us generalizing s with
  | nil => exact r
  | cons u us ih =>
    rw [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hr := ih _ ok.2 r
    rw [pulse_length] at hr
    rw [fee,timed_add]
    exact pulse_run h s u ok.1 hr

theorem fee_append (w B : ℕ) (a b : List Beat) :
    fee w B (a++b)=fee w B a+fee w B b := by
  induction a with
  | nil => rw [List.nil_append,fee,Nat.zero_add]
  | cons u us ih => rw [List.cons_append,fee,fee,ih,Nat.add_assoc]

def rep (p : List Beat) : ℕ → List Beat
  | 0 => []
  | j+1 => p++rep p j

theorem rep_fee (w B : ℕ) (p : List Beat) (j : ℕ) :
    fee w B (rep p j)=j*fee w B p := by
  induction j with
  | zero => rw [rep,fee,Nat.zero_mul]
  | succ j ih => rw [rep,fee_append,ih,Nat.succ_mul,Nat.add_comm]

/-- The successful path shifts the row at the very end. In the overshoot
case even its final division and multiplication are charged. -/
def pattern (e : ℕ) (overshoot : Bool) : List Beat :=
  [.arm] ++ rep [.turn,.put] e ++ [.turn] ++
  rep [.turn,.turn,.take,.turn] e ++ [.turn,.turn,.disarm,.turn,.turn] ++
  rep [.turn] e ++ (if overshoot then [] else [.turn])

theorem pattern_cost (w B e : ℕ) (overshoot : Bool) :
    fee w B (pattern e overshoot)+4*B*overshoot.toNat =
      4*B*(6+5*e)+2+2*e*(w+1) := by
  unfold pattern
  cases overshoot <;> simp only [fee_append,rep_fee,fee,Beat.fee,
    Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,ite_false,ite_true] <;> ring

/- The arithmetic transcript is generated solely from the frozen V4
recursion. It is proof data; not one bit of it is loaded on the machine. -/

inductive Cue where
  | jump (target : Pair)
  | digit (target : Pair) (e : ℕ) (over : Bool)

def Cue.row : Cue → Pair
  | .jump s => s
  | .digit s _ _ => s

def Cue.beats : Cue → List Beat
  | .jump _ => [.turn,.turn]
  | .digit _ e over => pattern e over

def Cue.batch : Cue → ℕ
  | .jump _ => 1
  | .digit _ _ _ => 0

def Cue.miss : Cue → ℕ
  | .jump _ => 0
  | .digit _ _ over => over.toNat

def dest : Pair → List Cue → Pair
  | s,[] => s
  | _,c::cs => dest c.row cs

def total (f : Cue → ℕ) : List Cue → ℕ
  | [] => 0
  | c::cs => f c+total f cs

def batches := total Cue.batch
def misses := total Cue.miss
def debit (w B : ℕ) := total (fun e => fee w B e.beats)

theorem dest_append (s : Pair) (a b : List Cue) :
    dest s (a++b)=dest (dest s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem total_append (f : Cue → ℕ) (a b : List Cue) :
    total f (a++b)=total f a+total f b := by
  induction a with
  | nil => rw [List.nil_append,total,Nat.zero_add]
  | cons c cs ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

def chaseMap (D w : ℕ) : ℕ → Pair → List Cue
  | 0,_ => []
  | j+1,s =>
    if s.r=0 then [] else
    if (advance s).q≤D then
      .digit (advance s) (extra w (s.a/s.r)) false :: chaseMap D w j (advance s)
    else [.digit s (extra w (s.a/s.r)) true]

def stageMap (D z w : ℕ) (s : Pair) : List Cue :=
  if s.r=0 then [] else
    let m := (readHead z D s).mat
    .jump (m.apply s)::(if z≤m.l then [] else chaseMap D w 3 (m.apply s))

def routeMap (D z w : ℕ) : ℕ → Pair → List Cue
  | 0,_ => []
  | j+1,s =>
    let t := stage D z w s
    stageMap D z w s ++ (if t.done then [] else routeMap D z w j t.row)

def subtotal (w B k tries debt : ℕ) :=
  4*B*(2*k+6*tries+5*debt)+2*tries+2*debt*(w+1)

structure Score (w B k : ℕ) (s : Pair) (cs : List Cue) (t : Ticket) : Prop where
  last : dest s cs=t.row
  count : batches cs ≤ k
  loss : misses cs ≤ t.done.toNat
  price : debit w B cs+4*B*misses cs=subtotal w B (batches cs) t.tries t.debt

variable {s v : Pair} {t u : Ticket} {cs vs : List Cue} {z : ℕ}

theorem vacant (w B k : ℕ) (s : Pair) (stop : Bool) :
    Score w B k s [] ⟨s,stop,0,0⟩ := by
  refine ⟨rfl,Nat.zero_le _,Nat.zero_le _,?_⟩
  simp [debit,batches,misses,total,subtotal]

theorem digit_score (over : Bool) (e : ℕ) (base : Score w B 0 v cs t)
    (clean : misses cs+over.toNat≤t.done.toNat) (he : e=extra w (s.a/s.r)) :
    Score w B 0 s (.digit v e over::cs) (billOne w s t) := by
  refine ⟨base.last,?_,?_,?_⟩
  · change 0+batches cs≤0
    rw [Nat.zero_add]
    exact base.count
  · change over.toNat+misses cs≤t.done.toNat
    rwa [Nat.add_comm]
  change fee w B (pattern e over)+debit w B cs+4*B*(over.toNat+misses cs) =
    subtotal w B (0+batches cs) (1+t.tries) (extra w (s.a/s.r)+t.debt)
  rw [← he]
  calc
    _ = (fee w B (pattern e over)+4*B*over.toNat)+(debit w B cs+4*B*misses cs) := by ring
    _ = _ := by rw [pattern_cost,base.price];unfold subtotal;ring

theorem chase_score (D w B j : ℕ) (s : Pair) :
    Score w B 0 s (chaseMap D w j s) (chase D w j s) := by
  induction j generalizing s with
  | zero =>
    rw [chaseMap,chase]
    split
    · exact vacant w B 0 s true
    exact vacant w B 0 s false
  | succ j ih =>
    rw [chaseMap,chase]
    by_cases dead : s.r=0
    · rw [ite_eq_left dead,ite_eq_left dead]
      exact vacant w B 0 s true
    rw [ite_eq_right dead,ite_eq_right dead]
    by_cases accept : (advance s).q≤D
    · rw [ite_eq_left accept,ite_eq_left accept]
      exact digit_score false _ (ih (advance s)) (ih (advance s)).loss rfl
    rw [ite_eq_right accept,ite_eq_right accept]
    exact digit_score true _ (vacant w B 0 s true) (show 0+1≤1 by decide) rfl

theorem jump_score (s : Pair) (base : Score w B 0 v cs t) :
    Score w B 1 s (.jump v::cs) t := by
  refine ⟨base.last,?_,?_,?_⟩
  · change 1+batches cs≤1
    have := base.count
    omega
  · change 0+misses cs≤_
    rw [Nat.zero_add]
    exact base.loss
  change (4*B+(4*B+0))+debit w B cs+4*B*(0+misses cs) =
    subtotal w B (1+batches cs) t.tries t.debt
  calc
    _ = 8*B+(debit w B cs+4*B*misses cs) := by ring
    _ = _ := by rw [base.price];unfold subtotal;ring

theorem stage_score (D z w B : ℕ) (s : Pair) :
    Score w B 1 s (stageMap D z w s) (stage D z w s) := by
  simp only [stageMap,stage]
  by_cases dead : s.r=0
  · rw [ite_eq_left dead,ite_eq_left dead]
    exact vacant w B 1 s true
  rw [ite_eq_right dead,ite_eq_right dead]
  by_cases bulk : z≤(readHead z D s).mat.l
  · rw [ite_eq_left bulk,ite_eq_left bulk]
    exact jump_score s (vacant w B 0 _ false)
  rw [ite_eq_right bulk,ite_eq_right bulk]
  exact jump_score s (chase_score D w B 3 _)

theorem sequence_score (a : Score w B 1 s cs t) (open₁ : t.done≠true)
    (b : Score w B k t.row vs u) :
    Score w B (k+1) s (cs++vs) (BatchedConvergent.join t u) := by
  have bc : batches (cs++vs)=batches cs+batches vs := total_append _ _ _
  have mc : misses (cs++vs)=misses cs+misses vs := total_append _ _ _
  have dc : debit w B (cs++vs)=debit w B cs+debit w B vs := total_append _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [dest_append,a.last]
    exact b.last
  · rw [bc]
    have := a.count
    have := b.count
    omega
  · have f : t.done=false := Bool.eq_false_iff.mpr open₁
    have zero := a.loss
    rw [f,Bool.toNat_false] at zero
    rw [mc,Nat.eq_zero_of_le_zero zero,Nat.zero_add]
    exact b.loss
  rw [bc,mc,dc]
  calc
    _ = (debit w B cs+4*B*misses cs)+(debit w B vs+4*B*misses vs) := by ring
    _ = _ := by rw [a.price,b.price];simp only [subtotal,BatchedConvergent.join];ring

theorem route_score (D z w B k : ℕ) (s : Pair) :
    Score w B k s (routeMap D z w k s) (route D z w k s) := by
  induction k generalizing s with
  | zero => exact vacant w B 0 s false
  | succ k ih =>
    rw [routeMap,route]
    have h := stage_score D z w B s
    by_cases done : (stage D z w s).done=true
    · rw [ite_eq_left done,ite_eq_left done,List.append_nil]
      exact ⟨h.last,h.count.trans (by omega),h.loss,h.price⟩
    rw [ite_eq_right done,ite_eq_right done]
    exact sequence_score h done (ih _)

def script (d w A R D : ℕ) : List Cue :=
  if D<2 then [] else routeMap D (2^d) w (gas d D) (start A R)

def chosen (d w A R D : ℕ) := dest (start A R) (script d w A R D)

def ticks (w B : ℕ) (a : List Cue) := 4*B+(debit w B a+4*B)

theorem clock_exact (hd : 2≤d) (hw : 0<w) (rle : R≤A) (da : D≤A) (lo : 2≤D)
    (B : ℕ) :
    let a := script d w A R D
    let t := journey d w A R D
    batches a≤gas d D ∧ misses a≤1 ∧
      ticks w B a+4*B*misses a=tally B w (batches a) t.tries t.debt ∧
      ticks w B a≤allowance B w (gas d D) ((A.size-1)/w) := by
  let a := script d w A R D
  let t := journey d w A R D
  have h : Score w B (gas d D) (start A R) a t := by
    rw [show a=routeMap D (2^d) w (gas d D) (start A R) from
      ite_eq_right (not_lt_of_ge lo)]
    exact route_score _ _ _ _ _ _
  have loss : misses a≤1 := h.loss.trans (by cases t.done <;> decide)
  have e : ticks w B a+4*B*misses a=tally B w (batches a) t.tries t.debt := by
    unfold ticks
    calc
      _ = 8*B+(debit w B a+4*B*misses a) := by ring
      _ = _ := by rw [h.price];unfold subtotal tally;ring
  have cap : tally B w (batches a) t.tries t.debt≤tally B w (gas d D) t.tries t.debt := by
    unfold tally
    have c := h.count
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _
  have pr := (metered hd hw rle lo da B).2.2
  exact ⟨h.count,loss,e,(Nat.le_add_right _ _).trans (e.le.trans (cap.trans pr))⟩

theorem clock_limit (hd : 2≤d) (hw : 0<w) (rle : R≤A) (da : D≤A) (B : ℕ) :
    ticks w B (script d w A R D)≤allowance B w (gas d D) ((A.size-1)/w) := by
  by_cases small : D<2
  · rw [script,ite_eq_left small]
    change 4*B+(0+4*B)≤_
    rw [Nat.zero_add,← Nat.mul_two]
    exact (Nat.mul_le_mul_left _ (show 2≤2+20*gas d D+5*((A.size-1)/w) by omega)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact (clock_exact hd hw rle da (by omega) B).2.2.2

theorem chosen_eq (hd : 2≤d) (rle : R≤A) (da : D≤A) (w : ℕ) :
    words (Convergent.emit (chosen d w A R D) 0)=words (Convergent.choose A R D) := by
  rw [← same_choice hd rle da w]
  by_cases small : D<2
  · rw [chosen,script,ite_eq_left small,selected,ite_eq_left small]
    rfl
  have eq := (route_score D (2^d) w 0 (gas d D) (start A R)).last
  rw [chosen,script,ite_eq_right small,eq,selected,ite_eq_right small]
  rfl

/- The only boundary readback is the live register set and protected
lanes. Dirty scratch is deliberately ignored, including on overshoot.
There is no postcondition check on the emitted answer. -/

def registers (r : Bank) (s : Pair) : Bank := configure r s.a s.r s.p s.q s.v s.u

def written (r : Bank) (v : ℕ × ℕ × ℕ × ℕ) : Bank :=
  fun i => if clearAt i then 0 else if i=6 then v.2.2.1 else if i=7 then v.2.2.2
    else if i=4 then v.1 else if i=5 then v.2.1 else r i

theorem finish_registers (r : Bank) (s : Pair) :
    lastRow s.up (registers r s)=written r (words (Convergent.emit s 0)) := by
  funext i
  unfold lastRow written
  by_cases h : clearAt i=true
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]
  have t : registers r s 11=s.r := rfl
  rw [t]
  simp only [registers,configure,h,Bool.false_eq_true,ite_false,words,Convergent.emit]

def clean (v : Digits w) : Digits w :=
  fun i => if clearAt i then (if i.val≤13 then v i else low w 0) else v i

def reveal (w : ℕ) (c : Column (width w)) : Digits w := clean (getCol w c)

def visible (w : ℕ) (cs : Tape w) := cs.map (reveal w)

def letter (up : Bool) (v : Digits w) : Column (width w) :=
  putCol (lows w (lastRow up (nums v)))

theorem clear_letter (up : Bool) (v : Digits w) : letter up (clean v)=letter up v := by
  have same : lastRow up (nums (clean v))=lastRow up (nums v) := by
    funext i
    have a : nums (clean v) 11=nums v 11 := rfl
    unfold lastRow
    rw [a]
    by_cases e : clearAt i=true
    · rw [ite_eq_left e,ite_eq_left e]
    have b : nums (clean v) i=nums v i := by simp only [nums,clean,e,Bool.false_eq_true,ite_false]
    rw [b]
  unfold letter
  rw [same]

theorem last_map (up : Bool) (r : Bank) (f : ℕ → ℕ) (hz : f 0=0) :
    lastRow up (fun i => f (r i)) = fun i => f (lastRow up r i) := by
  funext i
  simp only [lastRow]
  split_ifs <;> first | rfl | exact hz.symm

theorem final_digit (w : ℕ) (up : Bool) (r : Bank) :
    letter up (reveal w (putCol (lows w r)))=putCol (lows w (lastRow up r)) := by
  rw [reveal,column_roundtrip,clear_letter,letter]
  have eq : nums (lows w r)=fun i => r i%2^w := rfl
  rw [eq,last_map up r (fun x => x%2^w) (by simp)]
  apply congrArg putCol
  funext i
  apply Fin.ext
  exact Nat.mod_mod _ _

theorem final_rows (w L : ℕ) (up : Bool) (r : Bank) :
    (visible w (rows w L r)).map (letter up)=rows w L (lastRow up r) := by
  induction L generalizing r with
  | zero => rfl
  | succ L ih =>
    have rest := ih (fun i => r i/2^w)
    rw [last_map up r (fun x => x/2^w) (Nat.zero_div _)] at rest
    rw [rows,rows,visible,List.map_cons,List.map_cons,final_digit]
    exact congrArg (List.cons _) rest

def finishFlow (d : ℕ) (up : Bool) (r : Cache w) (p : Option (Digits w)) (cs : Tape w) :=
  let v := EF09Sweep.flow (rule w d) ⟨.finish up,r,p⟩ cs
  (depart d v.1,v.2)

theorem finish_flow (d : ℕ) (up : Bool) (r : Cache w) (p : Option (Digits w)) (cs : Tape w) :
    finishFlow d up r p cs =
      (.exit,p.toList.map putCol ++ cs.map (fun c => letter up (getCol w c))) := by
  induction cs generalizing r p with
  | nil => cases p <;> rfl
  | cons c cs ih =>
    let v := lows w (lastRow up (nums (getCol w c)))
    have result := ih (lows _ blank) (some v)
    cases p with
    | none => exact result
    | some z => exact congrArg (fun a => (a.1,putCol z::a.2)) result

theorem finish_swept (d : ℕ) (up : Bool) (cs : Tape w) :
    swept d (.finish up) cs=(.exit,(visible w cs).map (letter up)) := by
  have done := finish_flow d up (lows _ blank) none cs
  rw [visible,List.map_map]
  have eq : letter up ∘ reveal w=fun c => letter up (getCol w c) := by
    funext c
    exact clear_letter up (getCol w c)
  rw [eq]
  exact done

def readback (L : ℕ) (r : Bank) (s : Pair) (t : Snap w) : Bool :=
  decide (t.held=none ∧ visible w t.cs=visible w (rows w L (registers r s)))

theorem reads_length {r : Bank} {t : Snap w} (ok : readback L r s t=true) :
    t.cs.length=L := by
  rw [readback,decide_eq_true_eq] at ok
  have eq := congrArg List.length ok.2
  rwa [visible,visible,List.length_map,List.length_map,row_count] at eq

def review (d L : ℕ) (r : Bank) : Pair → List Cue → Snap w → Bool
  | s,[],t => readback L r s t && decide (t.pc=.scan (.finish s.up))
  | s,c::cs,t => readback L r s t &&
      (fits d c.beats t && review d L r c.row cs (play d c.beats t))

def ready (d w L : ℕ) (r : Bank) : Snap w :=
  let y := swept d .init (rows w L r)
  ⟨y.1,y.2,none⟩

def checks (d w L : ℕ) (r : Bank) : Bool :=
  review d L r (start (r 1) (r 2)) (script d w (r 1) (r 2) (r 8)) (ready d w L r)

theorem end_run (h : Linked d P ι exit) (t : Snap w) (r : Bank)
    (ok : readback L r s t=true) (atEnd : t.pc=.scan (.finish s.up))
    (out : Runs P exit x (stack (rows w L (written r (words (Convergent.emit s 0)))) a)
      b tree) :
    Point P ι exit t x a b (timed (4*span w L) tree) := by
  have len := reads_length ok
  rw [readback,decide_eq_true_eq] at ok
  have eq : swept d (.finish s.up) t.cs =
      (.exit,rows w L (written r (words (Convergent.emit s 0)))) := by
    rw [finish_swept,ok.2,final_rows,finish_registers]
  unfold Point
  rw [atEnd,ok.1,← len]
  exact sweep (b:=b) h (.finish s.up) t.cs (by rw [eq];exact out)

theorem trace (h : Linked d P ι exit) (t : Snap w) (r : Bank)
    (ok : review d L r s cs t=true)
    (out : Runs P exit x
      (stack (rows w L (written r (words (Convergent.emit (dest s cs) 0)))) a) b tree) :
    Point P ι exit t x a b
      (timed (debit w (span w L) cs+4*span w L) tree) := by
  induction cs generalizing s t with
  | nil =>
    rw [review,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [show debit w (span w L) []=0 by rfl,Nat.zero_add]
    exact end_run h t r ok.1 ok.2 out
  | cons c cs ih =>
    rw [review,Bool.and_eq_true,Bool.and_eq_true] at ok
    have len := reads_length ok.1
    have later := ih _ ok.2.2 out
    have seg := play_run h c.beats t ok.2.1 later
    rw [len,← timed_add,← Nat.add_assoc] at seg
    exact seg

def image (w L : ℕ) (r : Bank) :=
  rows w L (written r (words (Convergent.choose (r 1) (r 2) (r 8))))

def clock (w d L : ℕ) (r : Bank) :=
  ticks w (span w L) (script d w (r 1) (r 2) (r 8))

theorem loaded (h : Linked d P ι exit) {r : Bank} (hot : Hot w d L r)
    (ok : checks d w L r=true)
    (out : Runs P exit x (stack (image w L r) a) b tree) :
    Runs P (station ι exit (.scan .init)) x (stack (rows w L r) a) b
      (timed (clock w d L r) tree) := by
  unfold image at out
  rw [← chosen_eq hot.digits hot.residue hot.cutoff w] at out
  unfold checks at ok
  have tail := trace h (ready d w L r) r ok out
  have initial := sweep (x:=x) (a:=a) (b:=b) (tree:=timed
      (debit w (span w L) (script d w (r 1) (r 2) (r 8))+4*span w L) tree)
    h .init (rows w L r) tail
  rw [row_count,← timed_add] at initial
  exact initial

theorem standalone {r : Bank} (hot : Hot w d L r) (ok : checks d w L r=true)
    (out : Runs P exit x (stack (image w L r) a) b tree) :
    Runs (program w d P exit) (.inl (.inl (.start (fresh .init)))) x
      (stack (rows w L r) a) b (timed (clock w d L r) tree) ∧
    clock w d L r ≤ allowance (span w L) w (gas d (r 8)) (((r 1).size-1)/w) := by
  have hw : 0<w := by have := hot.digits;have := hot.room;omega
  exact ⟨loaded (controller w d P exit) hot ok (lift w d exit out),
    clock_limit hot.digits hw hot.residue hot.cutoff _⟩

theorem keeps_clock (n : ℕ) (tree : Tree) (c : Bits) :
    (timed n tree).accept c=tree.accept c ∧ (timed n tree).leaves=tree.leaves ∧
    (timed n tree).time c=n+tree.time c := by
  induction n with
  | zero => rw [zero_add];exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [timed_succ,Tree.accept,Tree.leaves,Tree.time,ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,by omega⟩

/- The initializer and the no-active-batch branch have no readback
assumption. The same register image and finite table are used. -/

def lower (w : ℕ) (v : Bank) : Bank := fun i => v i%2^w
def higher (w : ℕ) (v : Bank) : Bank := fun i => v i/2^w

def nextCache (w : ℕ) (r x : Bank) : Cache w :=
  lows (8*w+8) (initCache r (lower w x))

def stopFlag (r x : Bank) :=
  decide ((r 1=0 ∧ x 2=0) ∨ (r 2=0 ∧ denom r x=0))

theorem zero_flag (w : ℕ) (p : Prop) [Decidable p] :
    (decide p).toNat%2^(8*w+8)=0 ↔ ¬p := by
  have two : 2≤2^(8*w+8) := Nat.one_lt_two_pow (by omega)
  rw [Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le two)]
  by_cases h : p <;> simp [h]

theorem fresh_mark (w : ℕ) (r x : Bank) : nums (nextCache w r x) 0=1 := by
  change 1%2^(8*w+8)=1
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

theorem split_zero (β x : ℕ) : (x%β=0 ∧ x/β=0) ↔ x=0 := by
  constructor
  · rintro ⟨h,g⟩
    have j := Nat.mod_add_div x β
    rwa [h,g,Nat.mul_zero,Nat.zero_add,eq_comm] at j
  rintro rfl
  exact ⟨Nat.zero_mod _,Nat.zero_div _⟩

theorem split_tiny (w x : ℕ) (hw : 0<w) :
    (x%2^w/2=0 ∧ x/2^w=0) ↔ x/2=0 := by
  have two : 2≤2^w := Nat.one_lt_two_pow hw.ne'
  constructor
  · rintro ⟨e,f⟩
    have y := Nat.mod_add_div x (2^w)
    rw [f,Nat.mul_zero,Nat.add_zero] at y
    rwa [y] at e
  intro e
  have u : x<2^w := by omega
  rw [Nat.mod_eq_of_lt u,Nat.div_eq_of_lt u]
  exact ⟨e,rfl⟩

theorem flag_cons (hw : 0<w) (r x : Bank) :
    stopFlag (nums (nextCache w r x)) (higher w x)=stopFlag r x := by
  have a : nums (nextCache w r x) 1=0 ↔ r 1=0 ∧ lower w x 2=0 := by
    change (decide (r 1≠0 ∨ lower w x 2≠0)).toNat%2^(8*w+8)=0 ↔ _
    rw [zero_flag]
    simp only [not_or,not_not]
  have b : nums (nextCache w r x) 2=0 ↔ r 2=0 ∧ denom r (lower w x)=0 := by
    change (decide (r 2≠0 ∨ denom r (lower w x)≠0)).toNat%2^(8*w+8)=0 ↔ _
    rw [zero_flag]
    simp only [not_or,not_not]
  have u : denom (nums (nextCache w r x)) (higher w x)=higher w x 8 := by
    rw [denom,fresh_mark,ite_eq_right (by decide : ¬(1:ℕ)=0)]
  have v : (denom r (lower w x)=0 ∧ higher w x 8=0) ↔ denom r x=0 := by
    by_cases e : r 0=0
    · rw [denom,denom,ite_eq_left e,ite_eq_left e]
      exact split_tiny w _ hw
    rw [denom,denom,ite_eq_right e,ite_eq_right e]
    exact split_zero _ _
  rw [Bool.eq_iff_iff,stopFlag,stopFlag,decide_eq_true_eq,decide_eq_true_eq,a,b,u,
    and_assoc,and_assoc,v]
  have e : (lower w x 2=0 ∧ higher w x 2=0) ↔ x 2=0 := split_zero _ _
  rw [e]

theorem configure_map (f : ℕ → ℕ) (hf : f 0=0) (r : Bank) (a b p q v u : ℕ) :
    configure (fun i => f (r i)) (f a) (f b) (f p) (f q) (f v) (f u) =
      fun i => f (configure r a b p q v u i) := by
  funext i
  simp only [configure]
  split_ifs <;> first | rfl | exact hf.symm

theorem mark_lt (r : Bank) (hw : 0<w) : initWord r<2^w := by
  have two : 2≤2^w := Nat.one_lt_two_pow hw.ne'
  unfold initWord
  split <;> omega

theorem first_digit (hw : 0<w) (r x : Bank) :
    lows w (initRegs r (lower w x))=lows w (initRegs r x) := by
  have eq := configure_map (fun v => v%2^w) (Nat.zero_mod _) x
    (x 1) (x 2) 0 (initWord r) (initWord r) 0
  simp only [Nat.zero_mod,Nat.mod_eq_of_lt (mark_lt r hw)] at eq
  change lows w (configure (fun i => x i%2^w) (x 1%2^w) (x 2%2^w)
    0 (initWord r) (initWord r) 0)=_
  rw [eq]
  funext i
  exact Fin.ext (Nat.mod_mod _ _)

theorem more_digits (hw : 0<w) (r x : Bank) :
    initRegs (nums (nextCache w r x)) (higher w x)=higher w (initRegs r x) := by
  have eq := configure_map (fun v => v/2^w) (Nat.zero_div _) x
    (x 1) (x 2) 0 (initWord r) (initWord r) 0
  simp only [Nat.zero_div,Nat.div_eq_of_lt (mark_lt r hw)] at eq
  have gone : initWord (nums (nextCache w r x))=0 := by
    rw [initWord,fresh_mark,ite_eq_right (by decide : ¬(1:ℕ)=0)]
  rw [initRegs,gone]
  exact eq

def boot (d : ℕ) (r : Cache w) (p : Option (Digits w)) (cs : Tape w) :=
  let y := EF09Sweep.flow (rule w d) ⟨.init,r,p⟩ cs
  (depart d y.1,y.2)

theorem boot_step (hw : 0<w) (d L : ℕ) (r : Cache w) (p : Option (Digits w)) (x : Bank) :
    boot d r p (rows w (L+1) x) =
    let v := boot d (nextCache w (nums r) x) (some (lows w (initRegs (nums r) x)))
      (rows w L (higher w x))
    (v.1,p.toList.map putCol ++ v.2) := by
  have move : (rule w d).step ⟨.init,r,p⟩ (putCol (lows w x)) =
      (⟨.init,nextCache w (nums r) x,some (lows w (initRegs (nums r) x))⟩,p.map putCol) := by
    change lineStep d ⟨.init,r,p⟩ (putCol (lows w x))=_
    rw [lineStep,column_roundtrip]
    change (Control.mk .init (nextCache w (nums r) x)
      (some (lows w (initRegs (nums r) (lower w x)))),p.map putCol)=_
    rw [first_digit hw]
  unfold boot
  rw [rows,EF09Sweep.flow,move]
  cases p <;> rfl

theorem boot_full (hw : 0<w) (d L : ℕ) (r : Cache w) (p : Option (Digits w)) (x : Bank)
    (hr : x 2<(2^w)^L) (hd : x 8<(2^w)^L) :
    boot d r p (rows w L x) =
    (.scan (if stopFlag (nums r) x then .finish true else .observe true),
      p.toList.map putCol ++ rows w L (initRegs (nums r) x)) := by
  induction L generalizing r p x with
  | zero =>
    have rzero : x 2=0 := Nat.lt_one_iff.mp hr
    have dzero : x 8=0 := Nat.lt_one_iff.mp hd
    have e : denom (nums r) x=0 := by simp [denom,dzero]
    have f : stopFlag (nums r) x=decide (nums r 1=0 ∨ nums r 2=0) := by
      simp only [stopFlag,rzero,e,and_true]
    rw [f]
    simp only [decide_eq_true_eq]
    cases p <;> rfl
  | succ L ih =>
    have rt := Gearbox.down (Nat.two_pow_pos w) hr
    have dt := Gearbox.down (Nat.two_pow_pos w) hd
    rw [boot_step hw]
    dsimp only
    rw [ih (nextCache w (nums r) x) (some (lows w (initRegs (nums r) x)))
      (higher w x) rt dt,flag_cons hw,more_digits hw]
    rw [rows]
    rfl

theorem hot_ready {r : Bank} (hot : Hot w d L r) :
    ready d w L r =
    ⟨.scan (if r 2=0 ∨ r 8<2 then .finish true else .observe true),
      rows w L (registers r (start (r 1) (r 2))),none⟩ := by
  have hw : 0<w := by have := hot.digits;have := hot.room;omega
  have z : nums (lows (8*w+8) blank)=blank := by
    funext i
    exact Nat.zero_mod _
  have f : stopFlag blank r=decide (r 2=0 ∨ r 8<2) := by
    simp only [stopFlag,denom,blank,ite_true,true_and]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have e := boot_full hw d L (lows _ blank) none r (hot.bounded 2) (hot.bounded 8)
  rw [z,f] at e
  change swept d .init (rows w L r)=_ at e
  rw [ready,e]
  simp only [decide_eq_true_eq]
  rfl

theorem inactive {r : Bank} (hot : Hot w d L r) (off : r 2=0 ∨ r 8<2) :
    checks d w L r=true ∧ clock w d L r=8*span w L := by
  have nil : script d w (r 1) (r 2) (r 8)=[] := by
    rw [script]
    by_cases lo : r 8<2
    · rw [ite_eq_left lo]
    have rz : r 2=0 := off.resolve_right lo
    rw [ite_eq_right lo,gas,Nat.add_comm 1,routeMap]
    simp [stageMap,stage,start,rz,finishAt]
  rw [checks,clock,nil,hot_ready hot,ite_eq_left off]
  constructor
  · rw [review,Bool.and_eq_true,decide_eq_true_eq,readback,decide_eq_true_eq]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  change 4*span w L+(0+4*span w L)=8*span w L
  ring

theorem no_active_run {r : Bank} (hot : Hot w d L r) (off : r 2=0 ∨ r 8<2)
    (out : Runs P exit x (stack (image w L r) a) b tree) :
    Runs (program w d P exit) (.inl (.inl (.start (fresh .init)))) x
      (stack (rows w L r) a) b (timed (8*span w L) tree) := by
  have q := inactive hot off
  rw [← q.2]
  exact (standalone hot q.1 out).1

/- No long word enters the matrix selector. The following exact
normalization lemma identifies the arithmetic obligation of the rolling
snapshot separately from the program and the receipt checker. -/

def tiny (g x : ℕ) := if g=0 then x else x/g
def ulp (g : ℕ) := if g=0 then 0 else 1

def compressed (z D : ℕ) (s : Pair) : Head :=
  let g := grain z s.a
  let f := grain z D
  ⟨ulp g,ulp f,tiny g s.a,tiny g s.r,tiny f s.p,tiny f s.q,tiny f D,ident⟩

theorem tiny_times (g x : ℕ) : tiny g x*max 1 g=trim g x := by
  by_cases h : g=0
  · simp [h,tiny,trim]
  rw [tiny,trim,ite_eq_right h,ite_eq_right h,max_eq_right (by omega : 1≤g)]

theorem ulp_times (g : ℕ) : ulp g*max 1 g=g := by
  by_cases h : g=0
  · simp [h,ulp]
  rw [ulp,ite_eq_right h,max_eq_right (by omega : 1≤g),Nat.one_mul]

theorem decompress (z D : ℕ) (s : Pair) :
    scale (max 1 (grain z s.a)) (max 1 (grain z D)) (compressed z D s)=BatchedConvergent.initial z D s := by
  simp only [scale,compressed,BatchedConvergent.initial,tiny_times,ulp_times]

theorem tile_exact {s : Pair} (r : Bank) (eq : headTable d r=compressed (2^d) D s) :
    chooseTile w d r=tile w (readHead (2^d) D s).mat := by
  rw [chooseTile,eq,readHead,← decompress,
    scale_plan _ _ _ _ _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))]
  rfl

theorem tile_fits (hd : 2≤d) (room : 2*d≤w) (h : Valid A R D s) (live : 0<s.r) :
    let m := (readHead (2^d) D s).mat
    let b := tile w m
    b.i.val=m.i ∧ b.j.val=m.j ∧ b.k.val=m.k ∧ b.l.val=m.l ∧ b.up=m.up := by
  have hz : 4≤(2:ℕ)^d := Nat.pow_le_pow_right (n:=2) (by decide) hd
  let m := (readHead (2^d) D s).mat
  obtain ⟨e,b,_⟩ := read_correct h live hz
  have top : m.l≤2^w := b.trans (by
    rw [← pow_mul,Nat.mul_comm d 2]
    exact Nat.pow_le_pow_right (by decide) room)
  exact ⟨min_eq_left (e.bounds.i.trans top),min_eq_left (e.bounds.j.trans top),
    min_eq_left (e.bounds.k.trans top),min_eq_left top,rfl⟩

/-- Arithmetic regression tests; not a claim that physical readback
has been discharged by evaluation for these large words. -/
theorem opposite_clocks :
    ticks 4 (span 4 6) (script 2 4 131072 65535 16)=93754 ∧
    ticks 4 (span 4 6) (script 2 4 131072 65537 16)=112500 ∧
    words (Convergent.emit (chosen 2 4 131072 65535 16) 0)=(2,1,0,2) ∧
    words (Convergent.emit (chosen 2 4 131072 65537 16) 0)=(2,1,2,0) := by
  decide +kernel

theorem edge_clocks :
    ticks 4 (span 4 6) (script 2 4 262144 1 262144)=93762 ∧
    ticks 4 (span 4 6) (script 2 4 262144 1 262143)=90638 ∧
    misses (script 2 4 262144 1 262144)=0 ∧
    misses (script 2 4 262144 1 262143)=1 ∧
    ticks 4 (span 4 3) (script 2 4 64 0 3)=3128 ∧
    ticks 4 (span 4 3) (script 2 4 64 64 1)=3128 := by
  decide +kernel

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.BatchedStack
