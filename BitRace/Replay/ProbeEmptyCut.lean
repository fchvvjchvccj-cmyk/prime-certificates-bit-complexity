import BitRace.Replay.ProbeCold

/-!
A finite-control bottleneck for an empty cut in one delayed write order.
This is a conditional lower bound, not a lower bound on all machines.
The tested layout pops the full first set of 64 rows before writing any
of the 20-bit rows. At that cut x,y,A,B and output are all empty.
Only the control address distinguishes the subsequent data. Neither fuel
nor elapsed time is an operand of a primitive transition.

The two applications below state explicitly what must be delivered:
readable Q, or Q and two arbitrary canonical residues. They are not a
claim that a Python program was translated into a formally verified Code.
-/
namespace BitRace.Replay.ProbeCold.EmptyCut

structure Frame (k : ℕ) where
  pc : Fin (k+1)
  x : Bits
  y : Bits
  a : Bits
  b : Bits
  out : Bits

variable {k : ℕ}

def emptyAt (q : Fin (k+1)) : Frame k := ⟨q,[],[],[],[],[]⟩

def eval (P : Code k) (coins : Bool) (fuel : ℕ) (s : Frame k) :=
  evolve P coins fuel s.pc s.x s.y s.a s.b s.out

/-- Continuation form of the native opcode table. It does not read fuel. -/
def dispatch {α : Type} (P : Code k) (coins : Bool) (s : Frame k)
    (stop : Option (Bool × Bits) → α) (go : Frame k → α) : α :=
  let ins := P s.pc
  let bit := ins.2.1
  let jump := ins.2.2
  match ins.1.val with
  | 0 => stop (if coins && !s.y.isEmpty then none else some (bit,s.out.reverse))
  | 1 => go ⟨jump s.x.head?, s.x.tail,s.y,s.a,s.b,s.out⟩
  | 2 => if coins && s.y.isEmpty then stop none
         else go ⟨jump s.y.head?,s.x,s.y.tail,s.a,s.b,s.out⟩
  | 3 => go ⟨jump none,s.x,s.y,bit::s.a,s.b,s.out⟩
  | 4 => go ⟨jump s.a.head?,s.x,s.y,s.a.tail,s.b,s.out⟩
  | 5 => go ⟨jump none,s.x,s.y,s.a,bit::s.b,s.out⟩
  | 6 => go ⟨jump s.b.head?,s.x,s.y,s.a,s.b.tail,s.out⟩
  | _ => go ⟨jump none,s.x,s.y,s.a,s.b,bit::s.out⟩

theorem native (P : Code k) (coins : Bool) (t : ℕ) (s : Frame k) :
    eval P coins (t+1) s = dispatch P coins s id (eval P coins t) := by
  rfl

/-- All continuations observe the same next state, not an early stop. -/
def Hop (P : Code k) (coins : Bool) (u v : Frame k) : Prop :=
  ∀ (α : Type) (stop : Option (Bool × Bits) → α) (go : Frame k → α),
    dispatch P coins u stop go = go v

inductive Paid (P : Code k) (coins : Bool) : ℕ → Frame k → Frame k → Prop where
  | zero (s : Frame k) : Paid P coins 0 s s
  | more {d : ℕ} {s u v : Frame k} :
    Hop P coins s u → Paid P coins d u v → Paid P coins (d+1) s v

variable {P : Code k} {coins : Bool} {s u v : Frame k} {d : ℕ}

theorem push (h : (P s.pc).1.val = 5) :
    Hop P coins s ⟨(P s.pc).2.2 none,s.x,s.y,s.a,(P s.pc).2.1::s.b,s.out⟩ := by
  intro α stop go
  simp only [dispatch,h]

theorem hop_unique (a : Hop P coins s u) (b : Hop P coins s v) : u = v :=
  (a _ (fun _ => s) id).symm.trans (b _ (fun _ => s) id)

theorem unique (a : Paid P coins d s u) (b : Paid P coins d s v) : u = v := by
  induction a generalizing v with
  | zero => cases b; rfl
  | more ha _ ih =>
    cases b with
    | more hb rest =>
      cases hop_unique ha hb
      exact ih rest

theorem fuel_exact (a : Paid P coins d s u) (t : ℕ) :
    eval P coins (d+t) s = eval P coins t u := by
  induction a with
  | zero => rw [Nat.zero_add]
  | more h _ ih =>
    rw [Nat.succ_add, native]
    exact (h _ id _).trans ih

theorem from_run (n : ℕ) (w : Bits)
    (a : Paid P coins d ⟨0,n.bits,w,[],[],[]⟩ u) (t : ℕ) :
    run k P coins n w (d+t) = eval P coins t u := by
  rw [start_eq]
  exact fuel_exact a t

/-- The schedule and delivery observation are shared across the inputs.
Even if every input arrives with a different remaining fuel, this fixed
length prefix of actual transitions depends only on its initial address. -/
def Delivers {β : Type} (P : Code k) (coins : Bool) (d : ℕ) (read : Bits → β)
    (label : β) : Prop :=
  ∃ pc : Fin (k+1), ∃ z : Frame k, Paid P coins d (emptyAt pc) z ∧ read z.b = label

theorem addresses {α β : Type} [Fintype α] (label : α → β) (read : Bits → β)
    (inj : Function.Injective label)
    (hit : ∀ i, Delivers P coins d read (label i)) :
    Fintype.card α ≤ k+1 := by
  let pc := fun i => Classical.choose (hit i)
  have one : Function.Injective pc := by
    intro i j same
    obtain ⟨x,hx,ex⟩ := Classical.choose_spec (hit i)
    obtain ⟨y,hy,ey⟩ := Classical.choose_spec (hit j)
    change Paid P coins d (emptyAt (pc i)) x at hx
    change Paid P coins d (emptyAt (pc j)) y at hy
    rw [same] at hx
    apply inj
    rw [← ex,← ey,unique hx hy]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pc one

/- The 64-row specialization. Numeric constants are tied to their exact
width formulas by the ground equalities below. bit positions are counted
from the first op5 written, so the top-first stack is reversed. -/
def col (w : Bits) (lane : ℕ) : ℕ :=
  ((List.range 64).map fun i =>
    ((w.reverse[20*i+lane]?).getD false).toNat * 2^i).sum

def qWord (w : Bits) := col w 0 + 2^64 * col w 1
def xWord (w : Bits) := col w 9 + 2^64*col w 10 + 2^128*col w 11 + 2^192*col w 12
def triple (w : Bits) := (qWord w,xWord w,col w 13)

abbrev p : ℕ := 18446744073709551615
abbrev span : ℕ := 340282366920938463444927863358058659840
abbrev m : ℕ := 170141183460469231713240559642174554112
abbrev center : ℕ := 57896044618658097708646941636650613544036532887374571884787758555008430243839

theorem parameters :
    p = 2^64-1 ∧ span = 2^64*p ∧ m = 2^127-2^64 ∧
    m = (p*p-1)/2 ∧ center = span*(p+m-1)-1 := by decide

def Legal (q : ℕ) := p ≤ q ∧ q ≤ span-3 ∧ q%2=1
def item (i : Fin m) : ℕ := p+2*i.val
def widthN (i : Fin m) : ℕ := span*item i-1

theorem valid (i : Fin m) : Legal (item i) := by
  have hi := i.isLt
  unfold m at hi
  unfold Legal item p span
  omega

theorem item_injective : Function.Injective item := by
  intro i j e
  unfold item at e
  apply Fin.ext
  omega

theorem cold (availability : ∀ q, Legal q → Delivers P coins (20*64) qWord q) :
    2^127-2^64 ≤ k+1 := by
  have h := addresses item qWord item_injective (fun i => availability _ (valid i))
  rw [Fintype.card_fin] at h
  rw [← parameters.2.2.1]
  exact h

/-- Pair the smaller input with its reflected larger partner. This
counts all the canonical X choices without computing a giant sum. -/
def mirror (i : Fin m) : Fin m := ⟨m-1-i.val, by omega⟩

theorem reflect (i : Fin m) : widthN i + widthN (mirror i) = 2*center := by
  have hi := i.isLt
  change (span*(p+2*i.val)-1)+(span*(p+2*(m-1-i.val))-1)=2*center
  unfold m at hi
  unfold span p center m
  omega

abbrev Index := Fin m × Fin center × Fin p

def label (z : Index) : ℕ × ℕ × ℕ :=
  if z.2.1.val < widthN z.1 then (item z.1,z.2.1.val,z.2.2.val)
  else (item (mirror z.1),2*center-1-z.2.1.val,z.2.2.val)

theorem label_injective : Function.Injective label := by
  intro a b eq
  rcases a with ⟨i,x,y⟩
  rcases b with ⟨j,u,v⟩
  have hx := x.isLt
  have hu := u.isLt
  have hi := i.isLt
  have hj := j.isLt
  simp only [label] at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq
  · exact Prod.ext (item_injective eq.1) (Prod.ext (Fin.ext eq.2.1) (Fin.ext eq.2.2))
  · omega
  · omega
  · have e := congrArg Fin.val (item_injective eq.1)
    change m-1-i.val = m-1-j.val at e
    have aij : i=j := Fin.ext (by omega)
    have ax : x=u := Fin.ext (by omega)
    exact Prod.ext aij (Prod.ext ax (Fin.ext eq.2.2))

theorem hot
    (availability : ∀ q, Legal q → ∀ x y, x < span*q-1 → y < p →
      Delivers P coins (20*64) triple (q,x,y)) :
    m * (center * p) ≤ k+1 := by
  have hit : ∀ z, Delivers P coins (20*64) triple (label z) := by
    intro z
    unfold label
    split
    · rename_i small
      exact availability _ (valid z.1) _ _ small z.2.2.isLt
    · have hx := z.2.1.isLt
      have eq := reflect z.1
      apply availability _ (valid (mirror z.1)) _ _ _ z.2.2.isLt
      change 2*center-1-z.2.1.val < widthN (mirror z.1)
      omega
  have bound := addresses label triple label_injective hit
  simpa only [Index,Fintype.card_prod,Fintype.card_fin] using bound

theorem bit_widths :
    2^126 < m ∧ m < 2^127 ∧ 2^445 < m*(center*p) ∧ m*(center*p) < 2^446 := by
  rw [show (445:ℕ) = 222+223 by decide, show (446:ℕ) = 223+223 by decide,
      Nat.pow_add, Nat.pow_add]
  decide

end BitRace.Replay.ProbeCold.EmptyCut
