import tools.e3.DeepExtract
import tools.e3.SingleWheel
import BitRace.Replay.OctantGate

/-! 只用一种编码和一道门。先恢复门禁，再读固定轮模数，最后自动提取三幂。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {z : Bits}
open SingleLate.Wheel
variable {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {f : Octant.Target 16384} {hk : 6 ≤ 16384}
  (B : Backend e (Octant.codec e hk f) M 3 S)

def target (f : Octant.Target 16384) (n : ℕ) := (f (MulDigit.digit 16384 n)).val

theorem pick (h : Late M n (target f n) z) : Octant.pick f n z = true := by
  apply decide_eq_true
  apply Fin.ext
  have e := h.gate
  rw [Marked.base] at e
  change OrderSample.base z % 8 = target f n
  omega

theorem selected (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) (f : Octant.Target 16384) :
    ∃ n p m z, b ≤ n.size ∧ x.Coprime n ∧ x ∣ n-1 ∧ Trap n p m ∧
      Late M n (target f n) z ∧ Octant.pick f n z = true := by
  obtain ⟨n,p,m,sz,unit,res,h,all⟩ := family hm b hx
  obtain ⟨z,late⟩ := all (target f n) (f (MulDigit.digit 16384 n)).isLt
  exact ⟨n,p,m,z,sz,unit,res,h,late,pick late⟩

noncomputable def routed (x : ℕ) [NeZero x] (hm : 131072 ≤ M) :=
  attach (B.job le_rfl hm Nat.prime_three (by decide)) x hm

noncomputable def trial (x : ℕ) [NeZero x] (hm : 131072 ≤ M) :
    Octant.Trial e hk f M (Board x (Half.Addr 16384 S)) where
  L := (routed B x hm).L
  q := (routed B x hm).q
  yes := (routed B x hm).yes
  steps := (routed B x hm).steps
  run n z live _ := (routed B x hm).run n z live

noncomputable def full (x : ℕ) [NeZero x] (hm : 131072 ≤ M) := (trial B x hm).job le_rfl hm

theorem actual [NeZero x] (hm : 131072 ≤ M) (unit : x.Coprime n)
    (late : Late M n (target f n) z) :
    (full B x hm).yes n z = B.yes n z ∧
    (full B x hm).steps n z = 8+(toll n+(Half.price 16384 n 3+B.steps n z)) := by
  simp only [full,Octant.Trial.job,trial,routed,SingleLate.Wheel.attach,Backend.job,pick late,
    ite_true,ite_eq_left unit,and_self]

theorem enters (h : Trap n p m) (late : Late M n (target f n) z) :
    Runs B.L (B.go true) []
      (stack (Mont.sheet e (Octant.codec e hk f) (limbs n.size 16384) (top 16384 n 3)
        (rest n 3) n (root n 3) 0 (Marked.base z)) []) []
      (TwoTests.ticks (B.steps n z) (B.yes n z)) := by
  have r := B.run _ _ late.bad.live
  rw [decide_eq_true h.fit,Half.output,nextFrame,ite_eq_left h.fit] at r
  exact r

theorem rejects (tests : B.Tests) (h : Trap n p m) (late : Late M n (target f n) z) :
    B.yes n z = false :=
  (tests _ _ late.bad.live h.fit).trans (stages h.large late.miss).2.2.2

theorem run [NeZero x] (hm : 131072 ≤ M) (unit : x.Coprime n) (tests : B.Tests)
    (h : Trap n p m) (late : Late M n (target f n) z) :
    Runs (full B x hm).L (full B x hm).q []
      (stack (Frame.ready e (Octant.codec e hk f) (limbs n.size 16384) n (Marked.base z)) []) []
      (TwoTests.ticks (8+(toll n+(Half.price 16384 n 3+B.steps n z))) false) := by
  have r := (full B x hm).run n z late.bad.live
  rw [(actual B hm unit late).2,(actual B hm unit late).1,rejects B tests h late] at r
  exact r

end BitRace.Replay.Composite.DeepHalf
