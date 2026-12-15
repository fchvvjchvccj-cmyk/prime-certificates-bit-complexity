import BitRace.Replay.StretchPairedBank

/-!
Two long divisions in one reverse sweep, including the high carry of n+1.
The divisor k+2 is a compile-time constant. The output has one row per
input bit and two finite remainders. The latter also test divisibility by
any fixed divisor of k+2. None of this finds unbounded prime factors.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Divide

open Replay Intake Turn Bank

variable {Q : Type} {n k : ℕ}

abbrev Rem (k : ℕ) := Fin (k+2)
abbrev Flow (k : ℕ) := Rem k × Rem k

def carry (r : Rem k) (x : Bool) : Rem k :=
  ⟨Nat.bit x r.val % (k+2),Nat.mod_lt _ (by omega)⟩

def takeBit (r : Rem k) (x : Bool) := decide (k+2 ≤ Nat.bit x r.val)

theorem divideBit (r : Rem k) (x : Bool) :
    (carry r x).val+(k+2)*(takeBit r x).toNat = Nat.bit x r.val := by
  have lim := r.isLt
  have small : Nat.bit x r.val < 2*(k+2) := by
    have t : x.toNat ≤ 1 := by cases x <;> decide
    rw [Nat.bit_val]
    omega
  change Nat.bit x r.val % (k+2)+(k+2)*(decide (k+2 ≤ Nat.bit x r.val)).toNat = _
  by_cases h : k+2 ≤ Nat.bit x r.val
  · rw [decide_eq_true h,Bool.toNat_true,mul_one,Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false h,Bool.toNat_false,mul_zero,add_zero,Nat.mod_eq_of_lt (by omega)]

theorem extend {M T : ℕ} {r : Rem k} (x : Bool) (h : r.val+(k+2)*T=M) :
    (carry r x).val+(k+2)*Nat.bit (takeBit r x) T=Nat.bit x M := by
  have j := divideBit r x
  rw [Nat.bit_val] at j
  rw [Nat.bit_val,Nat.bit_val]
  linear_combination j + 2*h

def incoming (s : Debt) : Option (Flow k) → Flow k
  | none => (0,⟨s.hi.toNat,lt_of_le_of_lt (show s.hi.toNat ≤ 1 by cases s.hi <;> decide)
      (by omega)⟩)
  | some r => r

def updatePair (r : Flow k) (v : Cell) := (carry r.1 v.lo,carry r.2 v.hi)

def emitPair (s : Debt) (r : Flow k) (v : Cell) : Cell :=
  ⟨v.x,(if s.a then Cell.s else Cell.ds) v,(if s.b then Cell.u else Cell.du) v,
   takeBit r.1 v.lo,takeBit r.2 v.hi,v.lo,v.hi⟩

def divide (k : ℕ) (s : Debt) : List Cell → Option (Flow k) × List Cell
  | [] => (none,[])
  | c::cs =>
    let z := divide k s cs
    let r := incoming s z.1
    (some (updatePair r c),emitPair s r c :: z.2)

structure Laws (s : Debt) (cs : List Cell) (r : Flow k) (out : List Cell) : Prop where
  size : out.length=cs.length
  x : digits Cell.x out=digits Cell.x cs
  sbit : digits Cell.s out=digits (if s.a then Cell.s else Cell.ds) cs
  ubit : digits Cell.u out=digits (if s.b then Cell.u else Cell.du) cs
  lo : digits Cell.lo out=digits Cell.lo cs
  hi : digits Cell.hi out=digits Cell.hi cs
  minus : r.1.val+(k+2)*digits Cell.ds out=digits Cell.lo cs
  plus : r.2.val+(k+2)*digits Cell.du out=digits Cell.hi cs+2^cs.length*s.hi.toNat

theorem invariant (k : ℕ) (s : Debt) (cs : List Cell) :
    Laws s cs (incoming s (divide k s cs).1) (divide k s cs).2 := by
  induction cs with
  | nil => constructor <;> simp [digits,divide,incoming]
  | cons c cs ih =>
    rw [divide]
    constructor
    · exact congrArg Nat.succ ih.size
    · exact congrArg (Nat.bit c.x) ih.x
    · exact congrArg (Nat.bit ((if s.a then Cell.s else Cell.ds) c)) ih.sbit
    · exact congrArg (Nat.bit ((if s.b then Cell.u else Cell.du) c)) ih.ubit
    · exact congrArg (Nat.bit c.lo) ih.lo
    · exact congrArg (Nat.bit c.hi) ih.hi
    · exact extend c.lo ih.minus
    · refine (extend c.hi ih.plus).trans ?_
      rw [digits,List.length_cons,pow_succ',Nat.bit_val,Nat.bit_val]
      ring

structure Cut (n : ℕ) (z : Bits) (s : Debt) (r : Flow k) (out : List Cell) : Prop where
  rows : out.length=n.size
  input : digits Cell.x out=n
  coords : (digits Cell.s out,digits Cell.u out)=((parts z).1 % n,(parts z).2 % n)
  low : digits Cell.lo out=n-1
  high : digits Cell.hi out+2^n.size*s.hi.toNat=n+1
  small : (n-1)/(k+2)=digits Cell.ds out ∧ (n-1) % (k+2)=r.1.val
  large : (n+1)/(k+2)=digits Cell.du out ∧ (n+1) % (k+2)=r.2.val

theorem result (k : ℕ) {z : Bits} {s : Debt} {cs : List Cell} (a : Layout n z s cs) :
    Cut n z s (incoming s (divide k s cs).1) (divide k s cs).2 := by
  have u := invariant k s cs
  have same : (digits Cell.s (divide k s cs).2,digits Cell.u (divide k s cs).2)
      = selected s cs := by
    rw [u.sbit,u.ubit,selected]
    split <;> split <;> rfl
  refine ⟨u.size.trans a.rows,u.x.trans a.input,same.trans a.residues,
    u.lo.trans a.low.2,?_,?_,?_⟩
  · rw [u.hi,a.high]
  · exact (Nat.div_mod_unique (by omega : 0 < k+2)).mpr
      ⟨u.minus.trans a.low.2,(incoming s (divide k s cs).1).1.isLt⟩
  · have e := u.plus
    rw [a.rows,a.high] at e
    exact (Nat.div_mod_unique (by omega : 0 < k+2)).mpr
      ⟨e,(incoming s (divide k s cs).1).2.isLt⟩

theorem menu {z : Bits} {s : Debt} {r : Flow k} {out : List Cell}
    (a : Cut n z s r out) {j : ℕ} (d : j ∣ k+2) :
    (j ∣ r.1.val ↔ j ∣ n-1) ∧ (j ∣ r.2.val ↔ j ∣ n+1) := by
  rw [← a.small.2,← a.large.2]
  exact ⟨Nat.dvd_mod_iff d,Nat.dvd_mod_iff d⟩

theorem carryMatters (j : ℕ) :
    (2^(j+1) % 2^(j+1))/2 ≠ (2^(j+1) : ℕ)/2 := by
  rw [Nat.mod_self,Nat.zero_div,pow_succ',Nat.mul_div_cancel_left _ (by decide)]
  exact (Nat.two_pow_pos j).ne

abbrev Stage (k : ℕ) (Q : Type) :=
  ((Bool × Option (Flow k)) × (Cell × Fin 7)) ⊕ Option (Flow k × Q)

abbrev PC (k : ℕ) (Q : Type) := Desk (Next (Slot (Stage k Q)))
abbrev Later (k : ℕ) (Q : Type) := Debt → Flow k → Q → Cmd (PC k Q)

def blank : Cell := ⟨false,false,false,false,false,false,false⟩

def put (v : Cell) (i : Fin 7) (x : Bool) : Cell :=
  match i.val with
  | 0 => {v with hi := x}
  | 1 => {v with lo := x}
  | 2 => {v with du := x}
  | 3 => {v with ds := x}
  | 4 => {v with u := x}
  | 5 => {v with s := x}
  | _ => {v with x := x}

def base (r : Option (Flow k)) : Stage k Q := .inl ((false,r),(blank,0))
def ready (s : Debt) (r : Option (Flow k)) : PC k Q := wire (.done s (base r))
def sending (s : Debt) (r : Option (Flow k)) (v : Cell) (i : Fin 7) : PC k Q :=
  wire (.done s (.inl ((true,r),(v,i))))
def leave (s : Debt) (r : Flow k) (q : Q) : PC k Q := wire (.done s (.inr (some (r,q))))

def receive (q : Q) (s : Debt) (r : Option (Flow k)) (v : Cell) (i : Fin 7) :
    Option Bool → PC k Q
  | none => if i=0 then leave s (incoming s r) q else wire (.done s (.inr none))
  | some x =>
    let t := put v i x
    if h : i.val+1 < 7 then wire (.done s (.inl ((false,r),(t,⟨i.val+1,h⟩))))
    else sending s (some (updatePair (incoming s r) t)) (emitPair s (incoming s r) t) 0

def after (s : Debt) (r : Option (Flow k)) (v : Cell) (i : Fin 7) : PC k Q :=
  if h : i.val+1 < 7 then sending s r v ⟨i.val+1,h⟩ else ready s r

def code (q : Q) (K : Later k Q) (s : Debt) : Stage k Q → Cmd (PC k Q)
  | .inl ((false,r),(v,i)) => .getA (receive q s r v i)
  | .inl ((true,r),(v,i)) => .putB (selectBit v i) (after s r v i)
  | .inr none => .halt false
  | .inr (some (r,t)) => K s r t

def linked (q : Q) (K : Later k Q) := Bank.linked (base none) (code q K)

theorem addresses (k : ℕ) [Fintype Q] :
    ∃ m : ℕ, ∃ e : Addr (PC k Q) ≃ Fin (m+1), e (active (rd none)) = 0 :=
  Bank.addresses

def mount : List Cell → Bits
  | [] => []
  | c::cs => packet c ++ mount cs

theorem space (cs : List Cell) : (mount cs).length=7*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [mount,List.length_append,show (packet c).length=7 from rfl,ih,List.length_cons]
    omega

theorem push (q : Q) (K : Later k Q) (s : Debt) (r : Option (Flow k)) (v : Cell)
    (a b : Bits) (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (ready s r) [] a (packet v ++ b) (wait w y)) :
    Runs (linked q K) (sending s r v 0) [] a b (wait (w+7) y) := by
  refine Runs.putB (bit := v.x) (q := sending s r v 1) rfl ?_
  refine Runs.putB (bit := v.s) (q := sending s r v 2) rfl ?_
  refine Runs.putB (bit := v.u) (q := sending s r v 3) rfl ?_
  refine Runs.putB (bit := v.ds) (q := sending s r v 4) rfl ?_
  refine Runs.putB (bit := v.du) (q := sending s r v 5) rfl ?_
  refine Runs.putB (bit := v.lo) (q := sending s r v 6) rfl ?_
  exact Runs.putB (bit := v.hi) (q := ready s r) rfl cont

theorem one (q : Q) (K : Later k Q) (s : Debt) (r : Option (Flow k)) (v : Cell)
    (a b : Bits) (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (ready s (some (updatePair (incoming s r) v)))
      [] a (packet (emitPair s (incoming s r) v) ++ b) (wait w y)) :
    Runs (linked q K) (ready s r) [] (packet v ++ a) b (wait (w+14) y) := by
  refine Runs.getA (j := receive q s r blank 0) rfl ?_
  refine Runs.getA (j := receive q s r {blank with hi := v.hi} 1) rfl ?_
  refine Runs.getA (j := receive q s r {blank with hi := v.hi,lo := v.lo} 2) rfl ?_
  refine Runs.getA (j := receive q s r ⟨false,false,false,false,v.du,v.lo,v.hi⟩ 3) rfl ?_
  refine Runs.getA (j := receive q s r ⟨false,false,false,v.ds,v.du,v.lo,v.hi⟩ 4) rfl ?_
  refine Runs.getA (j := receive q s r ⟨false,false,v.u,v.ds,v.du,v.lo,v.hi⟩ 5) rfl ?_
  refine Runs.getA (j := receive q s r ⟨false,v.s,v.u,v.ds,v.du,v.lo,v.hi⟩ 6) rfl ?_
  exact push q K s (some (updatePair (incoming s r) v)) (emitPair s (incoming s r) v)
    a b w y cont

theorem sweep (q : Q) (K : Later k Q) (s : Debt) (cs : List Cell) (a : Bits)
    (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (ready s (divide k s cs).1) [] a
      (mount (divide k s cs).2) (wait w y)) :
    Runs (linked q K) (ready s none) [] (store cs a) [] (wait (w+14*cs.length) y) := by
  induction cs generalizing a w with
  | nil => exact cont
  | cons c cs ih =>
    rw [store,show w+14*(c::cs).length=(w+14)+14*cs.length by rw [List.length_cons];omega]
    apply ih
    exact one q K s (divide k s cs).1 c a (mount (divide k s cs).2) w y cont

theorem activePass (q : Q) (K : Later k Q) {s : Debt} {cs : List Cell} {z : Bits}
    (a : Layout n z s cs) :
    ∃ r : Flow k, ∃ out : List Cell, Cut n z s r out ∧ (mount out).length=7*n.size ∧
      ∀ (w : ℕ) (y : Bool),
        Runs (linked q K) (leave s r q) [] [] (mount out) (wait w y) →
        Runs (linked q K) (ready s none) [] (store cs []) [] (wait (w+(14*n.size+1)) y) := by
  have e := result k a
  refine ⟨_,_,e,?_,?_⟩
  · rw [space,e.rows]
  · intro w y cont
    rw [show w+(14*n.size+1)=(w+1)+14*cs.length by rw [a.rows];omega]
    apply sweep
    exact Runs.getA (j := receive q s (divide k s cs).1 blank 0) rfl cont

def load (n : ℕ) (work : Bits → ℕ) := Bank.load n (fun z => work z+(14*n.size+1))

theorem connect (q : Q) (K : Later k Q) (ok : Eligible n) (work : Bits → ℕ)
    (service : ∀ (z : Bits) (s : Debt) (r : Flow k) (out : List Cell), z.length=2*n.size →
      Cut n z s r out → Runs (linked q K) (leave s r q)
        [] [] (mount out) (wait (work z) (test n z))) :
    Runs (linked q K) (rd none) n.bits [] [] (Intake.trace n (load n work)) := by
  apply Bank.connect (base none) (code q K) ok (fun z => work z+(14*n.size+1))
  intro z s cs h l
  obtain ⟨r,out,g,_,run⟩ := activePass q K l
  exact run _ _ (service z s r out h g)

theorem generator (work : Bits → ℕ) {z : Bits}
    (h : z ∈ (Intake.trace n (load n work)).leaves) :
    (Intake.trace n (load n work)).time z + z.length = work z+(38*n.size+5) := by
  have a := Bank.generator (n := n) (fun t => work t+(14*n.size+1)) h
  unfold load
  omega

theorem verifier (work : Bits → ℕ) (c : Bits) {limit : ℕ}
    (cap : ∀ z : Bits, z.length=2*n.size → work z ≤ limit) :
    (Intake.trace n (load n work)).time c + 1 ≤ limit+36*n.size+6 := by
  have a := Bank.verifier (n := n) (fun z => work z+(14*n.size+1)) c
    (limit := limit+14*n.size+1) (by
      intro z h
      have := cap z h
      omega)
  unfold load
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Divide
