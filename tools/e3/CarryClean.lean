import tools.e3.CarryWatch
import LucasRise

/-! 第十轮的清带实现按实际执行的平方次数收费。 -/
namespace BitRace.Replay.Composite.CarryTrap.Watch

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.EF.Criterion.LucasWatch
open BitRace.Marked.MontGuard

variable {n v j N x c M pre : ℕ} {z : Bits} {S : Type}
    {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} {J : Dispatch.Job e ext M S}
    {codec : LucasSweep.Codec 16384} {ι : Place 16384 → S}
    {exit out : Verdict → S} {a b : Bits} {tree : Tree}

theorem count_eq (y : ZMod n) (r : ℕ) : squares y r = LucasWatch.count y r := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih => rw [squares,LucasWatch.count,ih]

theorem cost_both (hm : (v : ZMod n) ≠ -1) (hp : (v : ZMod n) ≠ 1)
    (K N j : ℕ) :
    let work := squares (v : ZMod n) (j+2) * LucasSweep.bill K N
    work ≤ LucasSweep.total K N (used n v j) ∧
    work ≤ used n v j * LucasSweep.bill K N + (j+1) := by
  rw [count_eq]
  exact LucasWatch.charged K N j hm hp

/-- 仍需给出真实入口、出口和比对布线。允许提前命中，末栈 B 精确恢复。 -/
theorem clean_over (hm : 131072 ≤ M) (live : Dispatch.reached 16384 M n z)
    (hc : c ≤ n.size) (neg : (v : ZMod n) ≠ -1) (pos : (v : ZMod n) ≠ 1)
    (many : 902 ≤ squares (v : ZMod n) (j+2))
    (width : N = limbs n.size 16384) (code : Wired J.L codec ι exit)
    (hg : ∀ f, J.L (exit f) = .getB (cleanRoute (ι (beginAt 16384)) exit out f))
    (hx : x < 2*n) (rep : x ≡ (2^16384)^N*v [MOD n])
    (enter : Clock.Enters J n z (ι (beginAt 16384))
      (stack (LucasSweep.ready codec N x n) a) (LucasSweep.tape j b) pre)
    (tail : ∀ y, y < 2*n → y ≡ (2^16384)^N*v^(2^used n v j) [MOD n] →
      Runs J.L (out (flags n (v^(2^used n v j)))) []
        (stack (LucasSweep.ready codec N y n) a) b tree) :
    ¬ J.Remaining n c := by
  subst N
  obtain ⟨hn,hr,hu⟩ := fit (by decide : 0 < 16384) live.2.1.pos
  have run := untilClean code hg (by decide) hn live.2.1 hr hu hx rep tail
  have hh := Clock.join live enter run
  rw [timed_time,sameColumns] at hh
  have := (cost_both neg pos 16384 (limbs n.size 16384) j).2
  have := tree.time_pos []
  exact fun ok => Clock.too_many (hm.trans live.1) hc many (by omega) (ok z live)

end BitRace.Replay.Composite.CarryTrap.Watch
