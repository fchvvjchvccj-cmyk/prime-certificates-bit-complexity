import tools.e3.DeepGate
import tools.e3.CarrySweep

/-! 用实际可接线的双轮平方计数。允许中间换帧、乘法、读带与提前退出。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {z : Bits}
open LucasWatch (Verdict watch hit expand)

variable {S : Type} {P : S → Cmd S} {N j : ℕ} {s : S} {a b' : Bits} {tree : Tree}

/-- 树 tree 保留全部非平方工作。每个 square 节点都必须展示入口与检验后的后继。 -/
inductive Route (P : S → Cmd S) (n N : ℕ) : S → Bits → Bits → Tree → ℕ → Prop where
  | done {s : S} {a b : Bits} {tree : Tree} (r : Runs P s [] a b tree) : Route P n N s a b tree 0
  | link {s s' : S} {a b a' b' : Bits} {tree : Tree} {j fee : ℕ}
      (r : ∀ t, Runs P s' [] a' b' t → Runs P s [] a b (timed fee t))
      (tail : Route P n N s' a' b' tree j) : Route P n N s a b (timed fee tree) j
  | square {a b : Bits} {tree : Tree} {j x : ℕ} {codec : LucasSweep.Codec 16384}
      {wire : LucasPair.Place 16384 → S} {out : Verdict → S}
      (code : LucasPair.Wired P codec wire out) (small : x < 2*n)
      (tail : ∀ y : ℕ, y < 2*n → (2^16384)^N*y ≡ x*x [MOD n] →
        Route P n N (out (hit (expand ((LucasSweep.ready codec N y n).foldr
          (watch codec) .empty)))) (stack (LucasSweep.ready codec N y n) a) b tree j) :
      Route P n N (wire (LucasPair.beginAt 16384))
        (stack (LucasSweep.ready codec N x n) a) b tree (j+1)

theorem Route.exact (r : Route P n N s a b' tree j) (ho : Odd n)
    (hn : 0 < N) (fit : 4*n ≤ (2^16384)^N) :
    Runs P s [] a b' (timed (j*LucasPair.price 16384 N) tree) := by
  induction r with
  | done r => rw [zero_mul];exact r
  | link r _ ih =>
    rw [← timed_add,add_comm,timed_add]
    exact r _ ih
  | square code small _ ih =>
    rw [add_mul,one_mul,add_comm,timed_add]
    exact LucasPair.raw code hn ho fit small ih

open SingleLate.Wheel
variable {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {f : Octant.Target 16384} {hk : 6 ≤ 16384}
  (B : Backend e (Octant.codec e hk f) M 3 S)

def HalfPath (n : ℕ) (z : Bits) (tree : Tree) (j : ℕ) :=
  let N := limbs n.size 16384
  Route B.L n N (B.go true)
    (stack (Mont.sheet e (Octant.codec e hk f) N (top 16384 n 3)
      (rest n 3) n (root n 3) 0 (Marked.base z)) []) [] tree j

theorem path_time (h : Trap n p m) (late : Late M n (target f n) z)
    (path : HalfPath B n z tree j) :
    B.steps n z + 1 = tree.time [] + j*LucasPair.price 16384 (limbs n.size 16384) := by
  have big : 8*16384 ≤ n.size := h.big
  have hn := (BitRace.Marked.MontGuard.layout le_rfl big).1
  have r := Route.exact path h.odd (by omega) (fits le_rfl big)
  have eq := CarryTrap.Clock.unique (enters B h late) r
  simpa only [TwoTests.ticks_time,timed_time] using congrArg (fun t : Tree => t.time []) eq

end BitRace.Replay.Composite.DeepHalf
