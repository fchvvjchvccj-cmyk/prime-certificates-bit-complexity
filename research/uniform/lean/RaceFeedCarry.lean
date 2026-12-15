import RaceFeedFuse

/-! 两路普通迹同时加 n 减二。进位用 0 至 3 表示实际的 −2 至 1。
    在已计算差值的入口关闭修正，共用同一张控制表。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

abbrev Carry := Fin 4

variable {K : ℕ}

def bump (x n : Digit K) (c : Carry) := x.val+n.val+c.val+2*(2^K-1)

theorem small (x n : Digit K) (c : Carry) : bump x n c / 2^K < 4 := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^K)).mpr
  have := x.isLt
  have := n.isLt
  have := c.isLt
  unfold bump
  omega

def advance (x n : Digit K) (c : Carry) : Carry × Digit K :=
  (⟨_,small x n c⟩,digit K (bump x n c))

theorem step {x n X : ℕ} {c : Carry} (h : X+2=x+n+c.val) :
    (advance (digit K x) (digit K n) c).2=digit K X ∧
    X/2^K+2=x/2^K+n/2^K+(advance (digit K x) (digit K n) c).1.val := by
  let B := 2^K
  let t := bump (digit K x) (digit K n) c
  have pos : 0<B := by unfold B;positivity
  have eq : X+B*2=t+B*(x/B+n/B) := by
    have ex := Nat.mod_add_div x B
    have en := Nat.mod_add_div n B
    change X+B*2=x%B+n%B+c.val+2*(B-1)+B*(x/B+n/B)
    rw [mul_add]
    omega
  constructor
  · have he := congrArg (fun z => z%B) eq
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at he
    exact Fin.ext he.symm
  · change X/B+2=x/B+n/B+t/B
    have he := congrArg (fun z => z/B) eq
    rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos] at he
    omega

abbrev Mode := Option (Carry × Carry)

def adjust (x y n : Digit K) : Mode → Mode × Digit K × Digit K
  | none => (none,x,y)
  | some (a,b) =>
    let p := advance x n a
    let q := advance y n b
    (some (p.1,q.1),p.2,q.2)

def Rel (x y n X Y : ℕ) : Mode → Prop
  | none => X=x ∧ Y=y
  | some (a,b) => X+2=x+n+a.val ∧ Y+2=y+n+b.val

theorem shift {x y n X Y : ℕ} {s : Mode} (h : Rel x y n X Y s) :
    let r := adjust (digit K x) (digit K y) (digit K n) s
    r.2.1=digit K X ∧ r.2.2=digit K Y ∧ Rel (x/2^K) (y/2^K) (n/2^K) (X/2^K) (Y/2^K) r.1 := by
  cases s with
  | none =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨u,v⟩ := h
    obtain ⟨ex,tx⟩ := step (K:=K) u
    obtain ⟨ey,ty⟩ := step (K:=K) v
    exact ⟨ex,ey,tx,ty⟩

end BitRace.OrbitEnd.Feed
