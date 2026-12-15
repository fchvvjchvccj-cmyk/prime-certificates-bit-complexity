import tools.e3.LengthExample

/-! 每列装有原位长、轮内计数、半模数、余数与进度位。先写标志位以便直接计数。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def col (b d h r u : Bool) : Column 5 := ⟨[u,b,d,h,r],rfl⟩

def rows : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (Column 5)
  | 0,_,_,_,_,_ => []
  | s+1,b,d,h,r,f =>
    col (lo b) (lo d) (lo h) (lo r) (decide (f=0)) ::
      rows s (b/2) (d/2) (h/2) (r/2) (f-1)

theorem row_length (s b d h r f : ℕ) : (rows s b d h r f).length=s := by
  induction s generalizing b d h r f with
  | zero => rfl
  | succ s ih => rw [rows,List.length_cons,ih]

theorem stack_length (s b d h r f : ℕ) : (stack (rows s b d h r f) []).length=6*s+1 := by
  induction s generalizing b d h r f with
  | zero => rfl
  | succ s ih =>
    change (stack (rows s (b/2) (d/2) (h/2) (r/2) (f-1)) []).length+6=_
    rw [ih];omega

def small (n : ℕ) := decide (2 ≤ n)
theorem carry_bit (n : ℕ) (lt : n < 4) : (small n).toNat = n/2 := by
  by_cases e : 2 ≤ n
  · simp [small,e];omega
  · simp [small,e];omega

structure Spin where
  neg : Bool
  c : Fin 4
  plus : Bool
  same : Bool
  zero : Bool
  cmp : Sign
  deriving Fintype

def spin (neg : Bool) : Spin := ⟨neg,if neg then 2 else 3,true,true,true,.same⟩

def sub (a : Bool) (h : ℕ) := if a then 2*h else 0
def total (q : Spin) (h r : Bool) :=
  2*r.toNat + q.c.val + 2 - sub q.neg h.toNat

def carry (q : Spin) (h r : Bool) : Fin 4 :=
  ⟨total q h r / 2,by have := q.c.isLt;cases r <;> simp [total] <;> omega⟩

def digitStep (q : Spin) (b d h r u : Bool) : Spin × Column 5 :=
  let a := d.toNat + q.plus.toNat
  let t := total q h r
  (⟨q.neg,carry q h r,small a,q.same && decide (b=lo a),q.zero && !(lo t),
    order (t%2) h.toNat q.cmp⟩,col b (lo a) h (lo t) u)

def rule : Rule Spin 5 := fun q w =>
  digitStep q w.val[1]! w.val[2]! w.val[3]! w.val[4]! w.val.head!

theorem split_spin (q : Spin) (d h r z : ℕ)
    (e : 2*r+q.c.val=z+sub q.neg h+2) :
    let t := total q (lo h) (lo r)
    let a := (lo d).toNat+q.plus.toNat
    t%2=z%2 ∧ 2*(r/2)+t/2=z/2+sub q.neg (h/2)+2 ∧
    a%2=(d+q.plus.toNat)%2 ∧ d/2+(small a).toNat=(d+q.plus.toNat)/2 := by
  have p : q.plus.toNat ≤ 1 := by cases q.plus <;> decide
  simp only [total,digit]
  rw [carry_bit _ (by omega)]
  unfold sub at *
  split_ifs at * <;> omega

theorem lo_iff (a b : ℕ) : lo a = lo b ↔ a%2=b%2 := by
  constructor
  · intro e;rw [← digit,← digit,e]
  · intro e;unfold lo;rw [e]

theorem lo_zero (a : ℕ) : lo a = false ↔ a%2 = 0 := by
  change lo a = lo 0 ↔ _
  exact lo_iff a 0

end BitRace.Replay.Composite.FactorGate
