import tools.e3.GrowLive

/-! 区分串行试除费用和通过试除后的双轮平方费用。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing

open DeepHalf
variable {n p m a d t r b x M L : ℕ}
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.ShortOrder
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.Marked.MontGuard
variable {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {f : Octant.Target 16384} {hk : 6 ≤ 16384} {c : ℕ}

theorem enough (hb : 131072 ≤ b) : b^2+2 ≤ 2^(b/20) := by
  have sz := Density.small hb
  have h := Nat.pow_lt_pow_left (Nat.lt_size_self b) (by decide : 2 ≠ 0)
  rw [← pow_mul] at h
  have step := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b.size*2+1 ≤ b/20 by omega)
  rw [pow_succ] at step
  omega

/-- 仅限实际逐整数付费的实现。批筛及只除素数都需另证计费。 -/
theorem serial {ext : Mont.Ext 16384} (J : Dispatch.Job e ext M S)
    (bound : Quadratic) (hm : 131072 ≤ M) (hx : 0 < x) (b c : ℕ)
    (f : Octant.Target 16384)
    (scan : ∀ n z, Dispatch.reached 16384 M n z → Octant.pick f n z = true →
      x.Coprime n → (∀ d, 1 < d → d ≤ n.size^2+2 → ¬ d ∣ n) →
      n.size^2+1 ≤ J.steps n z) :
    ∃ n z, b ≤ n.size ∧ ¬ n.Prime ∧ Dispatch.reached 16384 M n z ∧
      Octant.pick f n z = true ∧ ¬ (J.core le_rfl hm).Deadline n c := by
  obtain ⟨n,p,m,sz,h,no⟩ := jacobsthal bound hm hx (b+c)
  obtain ⟨z,_,pick,live,_⟩ := h.chosen f
  have hb := h.trap.big
  have paid := scan n z live pick h.wheel (fun d a l => no d a (l.trans (enough hb)))
  refine ⟨n,z,by omega,h.trap.comp,live,pick,?_⟩
  intro ok
  have fee := ((J.exact_deadline le_rfl hm live.1 c).mp ok) z live
  have := CM.U_upper n.size
  have := CM.V_le_U n.size
  have := WordScan.width_small (by omega : 256 ≤ n.size)
  have room : 131072*n.size ≤ n.size^2 := by rw [sq];exact Nat.mul_le_mul_right _ hb
  omega

/-- 只要后继在同一字上实付原路径的费用，前置操作的额外开销取零也不够。 -/
theorem Stress.post (h : Stress M x n p m)
    (B : Backend e (Octant.codec e hk f) M 3 S) (tests : B.Tests)
    {z : Bits} (late : Late M n (target f n) z)
    {tree : Tree} {j : ℕ} (path : HalfPath B n z tree j) (bits : root n 3 < 2^(j+1))
    {S' : Type} {ext : Mont.Ext 16384} (J : Dispatch.Job e ext M S')
    (paid : B.steps n z ≤ J.steps n z) (hc : c ≤ n.size) :
    B.yes n z = false ∧ 15*n.size^2 ≤ J.steps n z ∧ ¬ J.Remaining n c := by
  have fee := ((prices B h.trap late path).2 bits).trans paid
  have hi := SquarePart.Cost.strict (K:=16384) (by have := h.trap.big;omega) hc fee
  refine ⟨rejects B tests h.trap late,fee,?_⟩
  intro ok
  have := ok z late.bad.live
  omega

end BitRace.Replay.Composite.DuoStop.Growing
