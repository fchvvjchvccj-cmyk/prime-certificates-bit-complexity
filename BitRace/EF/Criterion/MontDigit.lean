import BitRace.EF.Criterion.Radix
import BitRace.EF.Criterion.Roundtrip

/-! 双向交错模乘。正向读最低列取得两个乘数位，合并原累积量、乘数项和约化项。
    反向直接移去乘数及累积量的最低块。每轮使用相同列数。 -/

namespace BitRace.EF.Criterion.Mont

open MulDigit Sweep

variable {K x y n t m : ℕ}

structure State (K : ℕ) where
  fresh : Bool
  part : Digit K
  gain : Digit K
  carry : Fin (2 * 2^K)
  mark : Bool
  prior : Digit K
  deriving Fintype

def initial (K : ℕ) : State K := ⟨true,0,0,0,false,0⟩

def select (q : State K) (w : Lane K) : Digit K × Digit K :=
  let (x,y,n,t,_) := w
  if q.fresh then (x, low K n.val (t.val+x.val*y.val)) else (q.part,q.gain)

def send (q : State K) (w : Lane K) : State K × Lane K :=
  let (x,y,n,t,m) := w
  let (a,d) := select q w
  let v := q.carry.val + t.val + a.val*y.val + d.val*n.val
  (⟨false,a,d,⟨v/2^K % (2*2^K), Nat.mod_lt _ (by positivity)⟩,m,q.prior⟩,
   x,y,n,digit K v,q.mark)

def back (q : State K) (w : Lane K) : State K × Lane K :=
  let (x,y,n,t,m) := w
  (⟨q.fresh,q.part,q.gain,⟨t.val,by have := t.isLt; omega⟩,q.mark,x⟩,
   q.prior,y,n,digit K q.carry.val,m)

def forward (e : Lane K ≃ Column (width K)) : Rule (State K) (width K) :=
  fun q c => let h := send q (e.symm c); (h.1,e h.2)

def reverse (e : Lane K ≃ Column (width K)) : Rule (State K) (width K) :=
  fun q c => let h := back q (e.symm (revCol c)); (h.1,revCol (e h.2))

def rule (e : Lane K ≃ Column (width K)) (d : Bool) :=
  if d then reverse e else forward e

theorem head (K x y n t m : ℕ) :
    select (initial K) (lane K x y n t m) =
      (digit K x, low K n (t + x%2^K*y)) := by
  change (digit K x, low K (n%2^K) (t%2^K + x%2^K*(y%2^K))) = _
  simp only [low, ZMod.natCast_mod, Nat.cast_add,Nat.cast_mul]

theorem carry_fits (q : State K) (a d t y n : Digit K) :
    (q.carry.val + t.val + a.val*y.val + d.val*n.val) / 2^K < 2 * 2^K := by
  have pair (i j : Digit K) : i.val*j.val + 2*(2^K) ≤ (2^K)^2+1 := by
    let B := 2^K
    have hi : i.val ≤ B-1 := by have := i.isLt; unfold B; omega
    have hj : j.val ≤ B-1 := by have := j.isLt; unfold B; omega
    have ht := Nat.mul_le_mul hi hj
    have hp : 0 < B := by unfold B; positivity
    change _ + 2*B ≤ B^2+1
    nlinarith only [ht, Nat.sub_add_cancel hp]
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  nlinarith only [pair a y,pair d n,q.carry.isLt,t.isLt,show 0 < 2^K by positivity]

/-- 乘加与约化共用一次从低到高的进位传播。 -/
theorem bottom (K c t a y d n : ℕ) :
    let B := 2^K
    let A := c + t + a*y + d*n
    let v := c + t%B + a*(y%B) + d*(n%B)
    A%B = v%B ∧ A/B = v/B + t/B + a*(y/B) + d*(n/B) := by
  let B := 2^K
  have he : c + t + a*y + d*n =
      c + t%B + a*(y%B) + d*(n%B) + B*(t/B + a*(y/B) + d*(n/B)) := by
    linarith only [Nat.mod_add_div t B, congrArg (a * ·) (Nat.mod_add_div y B),
      congrArg (d * ·) (Nat.mod_add_div n B)]
  dsimp only
  rw [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by unfold B; positivity)]
  exact ⟨rfl,by ac_rfl⟩

end BitRace.EF.Criterion.Mont
