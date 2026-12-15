import RaceStreamLane
import RaceStrideChain

/-! 每次吸收三个指数位。零模数只用于使函数在原接口上全定义。 -/
namespace BitRace.PlusTrace.Turn.Stream
open History

variable {n : ℕ}

def fuse (x M : ZMod n) : ZMod n :=
  if n=0 then x^8*M else
    ↑(rows 8 n M.val (Order.pack n.size x.val) 8)

theorem fused (x M : ZMod n) : fuse x M=x^8*M := by
  unfold fuse
  split
  · rfl
  next h =>
    let : NeZero n := ⟨h⟩
    have hv := (valid 8 M.val (Nat.pos_of_ne_zero h) (Order.pack n.size x.val) 8).2
    rw [Order.unpack (x.val_lt.trans (Nat.lt_size_self n)),
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm] at hv
    exact hv

theorem window (x a : ZMod n) (c : ℕ) :
    fuse x (a^c)=Stride.stepPow a x 3 c := fused _ _

def pow3 (a : ZMod n) (e : ℕ) : ZMod n :=
  if e<8 then a^e else fuse (pow3 a (e/8)) (a^(e%8))
termination_by e
decreasing_by omega

theorem correct (a : ZMod n) (e : ℕ) : pow3 a e=a^e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [pow3]
    split
    · rfl
    · rw [fused,ih (e/8) (by omega),←pow_mul,←pow_add,Nat.div_add_mod' e 8]

theorem replaceFast (a : ZMod n) (e : ℕ) : pow3 a e=History.fast a e := by
  rw [correct,fast_eq,Strip.binary_eq]

def repeated (q : ℕ) (x : ZMod n) : ℕ → ZMod n
  | 0 => x
  | k+1 => pow3 (repeated q x k) q

theorem repeated_eq (q : ℕ) (x : ZMod n) (k : ℕ) :
    repeated q x k=power q x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeated,replaceFast,ih,power]

def inspect (n q j D y : ℕ) : Bool :=
  if 1<n ∧ 1<q ∧ q<n ∧ j<n.size ∧ 0<D ∧ D≤n.size ∧ 0<y ∧ y<n then
    if q^(j+1) ∣ n-1 ∧ n<(q^(j+1))^3 then
      Strip.decideAll q && (if Cover.rows (q^(j+1)) n=false then
        let v := repeated q (y:ZMod n) j
        if v=1 then false else decide (repeated q v D=1)
      else false)
    else false
  else false

theorem equivalent (n q j D y : ℕ) : inspect n q j D y=Order.check n q j D y := by
  rw [←History.inspect_eq]
  simp only [inspect,History.inspect,repeated_eq]

end BitRace.PlusTrace.Turn.Stream
