import BitRace.Replay.StretchPairedFibres

/-!
Specialized replacement for just the d=2 sweep. Read each old bank packet
MSB-first in seven getA commands and write only four putB commands. The
next stage receives rows LSB-first in the order half,u,s,x. No recovery of
the discarded successor, high, or low tracks is assumed. Five low bits of
n-1 and both nonzero flags are accumulated by the actual transition table.
The replay table and both physical stacks are identical on both sides.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Four

open Replay Intake Turn Bank Divide

variable {Q : Type} {n : ℕ}

abbrev Mark := Option (Flow 0) × Rem 30 × Bool × Bool

def empty : Mark := (none,0,false,false)
def value (s : Debt) (m : Mark) (c : Cell) := emitPair s (incoming s m.1) c

def step (s : Debt) (m : Mark) (c : Cell) : Mark :=
  (some (updatePair (incoming s m.1) c), carry m.2.1 c.lo,
    m.2.2.1 || (value s m c).s, m.2.2.2 || (value s m c).u)

def scan (s : Debt) : List Cell → Mark
  | [] => empty
  | c::cs => step s (scan s cs) c

def permit (m : Mark) := decide (m.2.1.val ≠ 0)
def live (m : Mark) := m.2.2.1 && m.2.2.2

theorem flag (x : Bool) (j : ℕ) :
    (decide (0<j) || x) = decide (0 < Nat.bit x j) := by
  rw [Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,Nat.bit_val]
  cases x <;> simp

theorem marks (s : Debt) (cs : List Cell) :
    (scan s cs).1 = (divide 0 s cs).1 ∧
    (scan s cs).2.1.val = digits Cell.lo cs % 32 ∧
    (scan s cs).2.2.1 = decide (0 < digits Cell.s (divide 0 s cs).2) ∧
    (scan s cs).2.2.2 = decide (0 < digits Cell.u (divide 0 s cs).2) := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,b,x,y⟩ := ih
    rw [scan,divide]
    simp only [step,value,a,x,y,digits]
    refine ⟨trivial,?_,flag _ _,flag _ _⟩
    change Nat.bit c.lo (scan s cs).2.1.val % 32 = _
    rw [b,Nat.bit_val,Nat.bit_val]
    omega

def viable (n : ℕ) (z : Bits) := 0 < (parts z).1 % n ∧ 0 < (parts z).2 % n

theorem gates {z : Bits} {s : Debt} {cs : List Cell} (pos : 0<n)
    (l : Layout n z s cs) :
    (permit (scan s cs)=true ↔ n%32 ≠ 1) ∧ (live (scan s cs)=true ↔ viable n z) := by
  obtain ⟨_,low,x,y⟩ := marks s cs
  have u := congrArg Prod.fst (Divide.result 0 l).coords
  have v := congrArg Prod.snd (Divide.result 0 l).coords
  change digits Cell.s (divide 0 s cs).2 = (parts z).1%n at u
  change digits Cell.u (divide 0 s cs).2 = (parts z).2%n at v
  rw [permit,live,low,l.low.2,x,y,u,v,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq,viable]
  exact ⟨by omega,Iff.rfl⟩

theorem nonzero {z : Bits} (ok : Eligible n) (h : Fibres.verdict n z=true) : viable n z := by
  let : Fact n.Prime := ⟨Fibres.sound n z h⟩
  rw [Fibres.verdict,ite_eq_right (not_lt.mpr ok.1),OddWheel.gate,decide_eq_true_eq] at h
  have odd := Nat.odd_iff.mpr h.2.1
  have pos (j : ℕ) (top : (j : ZMod n)^(n-1)=1) : 0<j%n := by
    by_contra! bad
    rw [← ZMod.natCast_mod,show j%n=0 by omega,Nat.cast_zero,
      zero_pow (by have := h.1;omega : n-1 ≠ 0)] at top
    exact zero_ne_one top
  exact ⟨pos _ (Relay.signs odd h.2.2.1),pos _ (Relay.signs odd h.2.2.2.1)⟩

def pack (c : Cell) : Bits := [c.ds,c.u,c.s,c.x]
def panel : List Cell → Bits
  | [] => []
  | c::cs => pack c ++ panel cs

theorem space (cs : List Cell) : (panel cs).length=4*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [panel,List.length_append,show (pack c).length=4 from rfl,ih,List.length_cons]
    omega

theorem saving (b : ℕ) : 11*b+1+3*b=14*b+1 := by omega

theorem samePanel (a b : List Cell) (h : panel a = panel b) :
    digits Cell.x a=digits Cell.x b ∧ digits Cell.s a=digits Cell.s b ∧
    digits Cell.u a=digits Cell.u b ∧ digits Cell.ds a=digits Cell.ds b := by
  induction a generalizing b with
  | nil => cases b <;> simp [panel,pack,digits] at *
  | cons v vs ih =>
    cases b with
    | nil => simp [panel,pack] at h
    | cons w ws =>
      simp only [panel,pack,List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨hd,hu,hs,hx,tail⟩ := h
      obtain ⟨x,s,u,d⟩ := ih ws tail
      exact ⟨by rw [digits,digits,hx,x],by rw [digits,digits,hs,s],
        by rw [digits,digits,hu,u],by rw [digits,digits,hd,d]⟩

def predicate (flag : Bool) (n i : ℕ) (v : ZMod n × ZMod n) := decide
  (1<n ∧ n%2=1 ∧ (v.1^i=1 ∨ v.1^i= -1) ∧ (v.2^i=1 ∨ v.2^i= -1) ∧
    (flag=true ∨ v.1^i ≠ 1 ∨ v.2^i ≠ 1) ∧
    ((n-1).primeFactors.erase 2).filter (fun q => v.1^((n-1)/q) ≠ 1 ∨ v.2^((n-1)/q) ≠ 1) =
      (n-1).primeFactors.erase 2)

def readRows (flag : Bool) (out : List Cell) :=
  predicate flag (digits Cell.x out) (digits Cell.ds out) (digits Cell.s out,digits Cell.u out)

theorem determined (flag : Bool) (a b : List Cell) (h : panel a=panel b) :
    readRows flag a=readRows flag b := by
  obtain ⟨x,s,u,d⟩ := samePanel a b h
  unfold readRows
  rw [x,s,u,d]

theorem wired {z : Bits} {s : Debt} {r : Flow 0} {out : List Cell} {flag : Bool}
    (ok : Eligible n) (cut : Cut n z s r out) (h : flag=true ↔ n%32 ≠ 1) :
    readRows flag out = Fibres.verdict n z := by
  have l : (n-1)/2=digits Cell.ds out := cut.small.1
  have x : digits Cell.s out=(parts z).1%n := congrArg Prod.fst cut.coords
  have y : digits Cell.u out=(parts z).2%n := congrArg Prod.snd cut.coords
  have e : flag=true ↔ n.Coprime 210 ∧ (n-1)%32 ≠ 0 := by
    rw [h,and_iff_right ok.2]
    have := ok.1
    omega
  rw [readRows,cut.input,← l,x,y,ZMod.natCast_mod,ZMod.natCast_mod,Fibres.verdict,
    ite_eq_right (not_lt.mpr ok.1),predicate,OddWheel.gate,Bool.eq_iff_iff,decide_eq_true_eq,
    decide_eq_true_eq,e]

abbrev Stage (Q : Type) :=
  (Mark × Cell × Fin 7) ⊕ (Mark × Cell × Fin 4) ⊕ Option (Bool × Q)
abbrev PC (Q : Type) := Desk (Next (Slot (Stage Q)))
abbrev More (Q : Type) := Debt → Bool → Q → Cmd (PC Q)

def start (m : Mark) : Stage Q := .inl (m,blank,0)
def readPC (s : Debt) (m : Mark) : PC Q := wire (.done s (start m))
def sendPC (s : Debt) (m : Mark) (v : Cell) (i : Fin 4) : PC Q :=
  wire (.done s (.inr (.inl (m,v,i))))
def dead (s : Debt) : PC Q := wire (.done s (.inr (.inr none)))
def onward (s : Debt) (flag : Bool) (q : Q) : PC Q :=
  wire (.done s (.inr (.inr (some (flag,q)))))

def close (s : Debt) (m : Mark) (q : Q) :=
  if live m then onward s (permit m) q else dead s

def get (q : Q) (s : Debt) (m : Mark) (v : Cell) (i : Fin 7) : Option Bool → PC Q
  | none => if i=0 then close s m q else dead s
  | some x =>
    let c := Divide.put v i x
    if h : i.val+1 < 7 then wire (.done s (.inl (m,c,⟨i.val+1,h⟩)))
    else sendPC s (step s m c) (value s m c) 0

def advance (s : Debt) (m : Mark) (v : Cell) (i : Fin 4) : PC Q :=
  if h : i.val+1 < 4 then sendPC s m v ⟨i.val+1,h⟩ else readPC s m

def code (q : Q) (K : More Q) (s : Debt) : Stage Q → Cmd (PC Q)
  | .inl (m,v,i) => .getA (get q s m v i)
  | .inr (.inl (m,v,i)) => .putB (selectBit v ⟨i.val,by omega⟩) (advance s m v i)
  | .inr (.inr none) => .halt false
  | .inr (.inr (some (flag,t))) => K s flag t

def linked (q : Q) (K : More Q) := Bank.linked (start empty) (code q K)

theorem addresses [Fintype Q] :
    ∃ k : ℕ, ∃ e : Addr (PC Q) ≃ Fin (k+1), e (active (rd none)) = 0 := Bank.addresses

theorem push (q : Q) (K : More Q) (s : Debt) (m : Mark) (v : Cell)
    (a b : Bits) (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (readPC s m) [] a (pack v ++ b) (wait w y)) :
    Runs (linked q K) (sendPC s m v 0) [] a b (wait (w+4) y) := by
  refine Runs.putB (bit := v.x) (q := sendPC s m v 1) rfl ?_
  refine Runs.putB (bit := v.s) (q := sendPC s m v 2) rfl ?_
  refine Runs.putB (bit := v.u) (q := sendPC s m v 3) rfl ?_
  exact Runs.putB (bit := v.ds) (q := readPC s m) rfl cont

theorem one (q : Q) (K : More Q) (s : Debt) (m : Mark) (v : Cell)
    (a b : Bits) (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (readPC s (step s m v))
      [] a (pack (value s m v) ++ b) (wait w y)) :
    Runs (linked q K) (readPC s m) [] (packet v ++ a) b (wait (w+11) y) := by
  refine Runs.getA (j := get q s m blank 0) rfl ?_
  refine Runs.getA (j := get q s m {blank with hi := v.hi} 1) rfl ?_
  refine Runs.getA (j := get q s m {blank with hi := v.hi,lo := v.lo} 2) rfl ?_
  refine Runs.getA (j := get q s m ⟨false,false,false,false,v.du,v.lo,v.hi⟩ 3) rfl ?_
  refine Runs.getA (j := get q s m ⟨false,false,false,v.ds,v.du,v.lo,v.hi⟩ 4) rfl ?_
  refine Runs.getA (j := get q s m ⟨false,false,v.u,v.ds,v.du,v.lo,v.hi⟩ 5) rfl ?_
  refine Runs.getA (j := get q s m ⟨false,v.s,v.u,v.ds,v.du,v.lo,v.hi⟩ 6) rfl ?_
  exact push q K s (step s m v) (value s m v) a b w y cont

theorem sweep (q : Q) (K : More Q) (s : Debt) (cs : List Cell) (a : Bits)
    (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (readPC s (scan s cs)) [] a
      (panel (divide 0 s cs).2) (wait w y)) :
    Runs (linked q K) (readPC s empty) [] (store cs a) [] (wait (w+11*cs.length) y) := by
  induction cs generalizing a w with
  | nil => exact cont
  | cons c cs ih =>
    rw [store,show w+11*(c::cs).length=(w+11)+11*cs.length by rw [List.length_cons];omega]
    apply ih
    refine one q K s (scan s cs) c a (panel (divide 0 s cs).2) w y ?_
    rw [scan,divide] at cont
    unfold value
    rw [(marks s cs).1]
    exact cont

def workAt (n : ℕ) (work : Bits → ℕ) (z : Bits) :=
  if 0 < (parts z).1%n ∧ 0 < (parts z).2%n then work z else 0

def Service (q : Q) (K : More Q) (n : ℕ) (work : Bits → ℕ) : Prop :=
  ∀ (z : Bits) (s : Debt) (r : Flow 0) (out : List Cell) (flag : Bool),
    z.length=2*n.size → Cut n z s r out → (flag=true ↔ n%32 ≠ 1) → viable n z →
    Runs (linked q K) (onward s flag q) [] [] (panel out) (wait (work z) (readRows flag out))

theorem pass (q : Q) (K : More Q) (work : Bits → ℕ) (ok : Eligible n)
    (svc : Service q K n work) {z : Bits} {s : Debt} {cs : List Cell}
    (hz : z.length=2*n.size) (l : Layout n z s cs) :
    Runs (linked q K) (readPC s empty) [] (store cs []) []
      (wait (workAt n work z+(11*n.size+1)) (Fibres.verdict n z)) := by
  rw [show workAt n work z+(11*n.size+1)=workAt n work z+1+11*cs.length by rw [l.rows];omega]
  apply sweep q K s cs [] (workAt n work z+1)
  refine Runs.getA (j := get q s (scan s cs) blank 0) rfl ?_
  change Runs (linked q K) (close s (scan s cs) q) [] [] _ _
  obtain ⟨permitEq,liveEq⟩ := gates (lt_of_lt_of_le (by decide : 0<1296) ok.1) l
  by_cases h : viable n z
  · rw [close,ite_eq_left (liveEq.mpr h),workAt,
      ite_eq_left (show 0 < (parts z).1%n ∧ 0 < (parts z).2%n from h)]
    have g := Divide.result 0 l
    have a := svc z s _ _ _ hz g permitEq h
    rw [wired ok g permitEq] at a
    exact a
  have bad : Fibres.verdict n z=false :=
    Bool.eq_false_iff.mpr (fun yes => h (nonzero ok yes))
  rw [close,ite_eq_right (fun e => h (liveEq.mp e)),workAt,
    ite_eq_right (show ¬ (0 < (parts z).1%n ∧ 0 < (parts z).2%n) from h),bad]
  exact Runs.halt rfl

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Four
