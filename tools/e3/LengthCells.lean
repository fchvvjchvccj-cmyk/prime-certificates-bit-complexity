import tools.e3.PowerFive
import BitRace.Replay.LogCount

/-! 每列三位，分别保存位长、候选因子、当前倍数。最低位先过栈。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def lo (n : ℕ) := decide (n%2=1)
def cell (b d r : Bool) : Column 3 := ⟨[b,d,r],rfl⟩

def rows : ℕ → ℕ → ℕ → ℕ → List (Column 3)
  | 0,_,_,_ => []
  | s+1,b,d,r => cell (lo b) (lo d) (lo r) :: rows s (b/2) (d/2) (r/2)

theorem row_length (s b d r : ℕ) : (rows s b d r).length=s := by
  induction s generalizing b d r with
  | zero => rfl
  | succ s ih => rw [rows,List.length_cons,ih]

theorem digit (n : ℕ) : (lo n).toNat = n%2 := by
  by_cases h : n%2=1
  · simp [lo,h]
  · simp [lo,h];omega

theorem initial (b : ℕ) :
    rows b.size b 0 0 = b.bits.map (fun x => cell x false false) := by
  induction b using Nat.binaryRec' with
  | zero => rfl
  | bit v n h ih =>
    rw [← Nat.size_eq_bits_len,Nat.bits_append_bit _ _ h,List.length_cons,Nat.size_eq_bits_len,rows]
    have e : lo (Nat.bit v n) = v := by
      cases v <;> simp [lo,Nat.bit_val]
    have f : Nat.bit v n / 2 = n := by cases v <;> simp [Nat.bit_val]; omega
    rw [e,f]
    exact congrArg (List.cons _) ih

inductive Sign where
  | less | same | more
  deriving DecidableEq

instance : Fintype Sign := ⟨{.less,.same,.more},by intro z;cases z <;> simp⟩

def order (r b : ℕ) (old : Sign) : Sign :=
  if r < b then .less else if b < r then .more else old

theorem higher (r b : ℕ) (z : Sign) :
    order (r/2) (b/2) (order (r%2) (b%2) z) = order r b z := by
  unfold order
  split_ifs <;> first | rfl | omega

structure State where
  inc : Bool
  carry : Bool
  sign : Sign
  deriving Fintype

def value (q : State) (d r : ℕ) := d + (if q.inc then 0 else r) + q.carry.toNat
def divisor (q : State) (d r : ℕ) := if q.inc then value q d r else d

def start (inc : Bool) : State := ⟨inc,inc,.same⟩

def pulse (q : State) (b d r : Bool) : State × Column 3 :=
  let t := value q d.toNat r.toNat
  (⟨q.inc,decide (2 ≤ t),order (t%2) b.toNat q.sign⟩,
    cell b (if q.inc then lo t else d) (lo t))

def action : Rule State 3 := fun q c => pulse q c.val.head! c.val[1]! c.val[2]!

def high (q : State) (b d r : ℕ) :=
  let t := value q (d%2) (r%2)
  State.mk q.inc (decide (2 ≤ t)) (order (t%2) (b%2) q.sign)

theorem split_value (q : State) (b d r : ℕ) :
    value (high q b d r) (d/2) (r/2) = value q d r / 2 ∧
    value q (d%2) (r%2) % 2 = value q d r % 2 := by
  have flag (a : ℕ) : (decide (2 ≤ a)).toNat = if 2 ≤ a then 1 else 0 := by split <;> simp_all
  obtain ⟨f,c,z⟩ := q
  cases f <;> cases c <;> simp only [value,high,flag,Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> omega

theorem pulse_eq (q : State) (b d r : ℕ) :
    action q (cell (lo b) (lo d) (lo r)) =
      (high q b d r,cell (lo b) (lo (divisor q d r)) (lo (value q d r))) := by
  change pulse q (lo b) (lo d) (lo r) = _
  have h : lo (value q (d%2) (r%2)) = lo (value q d r) := by
    rw [lo,lo,(split_value q b d r).2]
  simp only [pulse,digit,h,high,divisor]
  split <;> rfl

end BitRace.Replay.Composite.LengthGate
