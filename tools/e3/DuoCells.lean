import tools.e3.DuoShape

/-! 物理列只多存第二个余数位。利用小进位从共享的 h 生成两个半模数的各位。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def col (b d h r t u : Bool) : Column 6 := ⟨[u,b,d,h,r,t],rfl⟩

def rows : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (Column 6)
  | 0,_,_,_,_,_,_ => []
  | s+1,b,d,h,r,t,f =>
    col (lo b) (lo d) (lo h) (lo r) (lo t) (decide (f=0)) ::
      rows s (b/2) (d/2) (h/2) (r/2) (t/2) (f-1)

theorem row_length (s b d h r t f : ℕ) : (rows s b d h r t f).length=s := by
  induction s generalizing b d h r t f with
  | zero => rfl
  | succ s ih => rw [rows,List.length_cons,ih]

theorem stack_length (s b d h r t f : ℕ) : (stack (rows s b d h r t f) []).length=7*s+1 := by
  induction s generalizing b d h r t f with
  | zero => rfl
  | succ s ih =>
    change (stack (rows s (b/2) (d/2) (h/2) (r/2) (t/2) (f-1)) []).length+7=_
    rw [ih];omega


def skip (m : Option Bool) : ℕ := match m with
  | none => 0
  | some v => gap v

def raw (m : Option Bool) (c : Fin 8) (b h : Bool) :=
  4*h.toNat + c.val + 3 - skip m*b.toNat

def high (m : Option Bool) (c : Fin 8) (b h : Bool) : Fin 8 :=
  ⟨raw m c b h/2,by have := c.isLt;cases h <;> simp [raw] <;> omega⟩

def repr (m : Option Bool) (c : Fin 8) (b h n : ℕ) := 4*h+c.val=n+skip m*b+3

theorem digit_eq (m : Option Bool) (c : Fin 8) (e : repr m c b h n) :
    lo (raw m c (lo b) (lo h)) = lo n ∧
    repr m (high m c (lo b) (lo h)) (b/2) (h/2) (n/2) := by
  simp only [lo_iff,repr,high,raw,digit] at *
  cases m with
  | none => simp [skip] at *;omega
  | some v => cases v <;> simp [skip,gap] at * <;> omega

structure Dual where
  m : Bool
  c : Fin 8
  u : Fin 8
  a : Spin
  v : Spin
  deriving Fintype

def dual (m x y : Bool) : Dual := ⟨m,3,3,spin x,spin y⟩

def pick (c : Column 6) (a v : Column 5) : Column 6 :=
  col c.val[1]! a.val[2]! c.val[3]! a.val[4]! v.val[4]! c.val.head!

def merge : List (Column 6) → List (Column 5) → List (Column 5) → List (Column 6)
  | c::cs,a::as',v::vs => pick c a v :: merge cs as' vs
  | _,_,_ => []

theorem joined (s b d h r t f i j k l n p : ℕ) :
    merge (rows s b d h r t f) (FactorGate.rows s b i n j f) (FactorGate.rows s b k p l f) =
      rows s b i h j l f := by
  induction s generalizing b d h r t f i j k l n p with
  | zero => rfl
  | succ s ih => rw [rows,FactorGate.rows,FactorGate.rows,merge,ih,rows];rfl

def turn (q : Dual) (b d h r t u : Bool) : Dual × Column 6 :=
  let a := digitStep q.a b d (lo (raw (some q.m) q.c b h)) r u
  let v := digitStep q.v b d (lo (raw none q.u b h)) t u
  (⟨q.m,high (some q.m) q.c b h,high none q.u b h,a.1,v.1⟩,pick (col b d h r t u) a.2 v.2)

def rule : Rule Dual 6 := fun q w =>
  turn q w.val[1]! w.val[2]! w.val[3]! w.val[4]! w.val[5]! w.val.head!

end BitRace.Replay.Composite.DuoGate
