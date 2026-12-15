import tools.e0a.JoinStride

/-! 同一张固定表中，间距筛只在命中时提前停。试除压力族完整承担未命中扫描，无需叠加旧三位门。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}

open Early
open SingleLate.Wheel
variable {S : Type} {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    {P : Pattern 16384 3} {hk : 6 ≤ 16384} (hm : 131072 ≤ M) (B : Branch e d P hk M S)

namespace GapScan

theorem larger (high : 131072 ≤ n.size) : 1<n := by
  by_contra! le
  have := (Nat.size_le_size le).trans Nat.size_one.le
  omega

theorem preserves (big : M ≤ n.size) (ho : Odd n) (miss : ¬Stride.detects n) (z : Bits) :
    let D := earlyScout e d hm
    let T := mainEngine hm B
    accepted hm B n z=D.answer T n z ∧
    price hm B n z=wait n+D.work T n z := by
  have no : flag n ≠ true := mt (spec ho (larger (hm.trans big))).1.mp miss
  simp only [price,accepted,Scout.answer,Scout.work,ite_eq_right (not_lt.mpr big),
    ite_eq_left ho,ite_eq_right no]
  exact ⟨trivial,by omega⟩

theorem arrives (st : Stress M W n p m) (impl : Implements B) (h : Hard P hk M n z) :
    let R := (plan hm B).tree n
    z ∈ R.leaves ∧ R.time z=wait n+charge B n z ∧ R.accept z=false := by
  have g := clock hm B
  have len := h.live.2.2.1
  have old := original hm B st impl h
  have h' := (earlyScout e d hm).book (mainEngine hm B) (Sample.regular 3)
    le_rfl hm (fitsWord _ _ hm)
  have o := preserves hm B h.live.1 h.live.2.1 (no_bank st).2 z
  refine ⟨(g.leaf n z).mpr len,(g.time n z len).trans ?_,(g.accepts n z len).trans ?_⟩
  · rw [o.2,add_left_comm]
    exact congrArg (wait n + ·) ((h'.time n z len).symm.trans old.2.1)
  exact o.1.trans ((h'.accepts n z len).symm.trans old.2.2)

theorem intercept (big : M ≤ n.size) (ho : Odd n)
    (hit : Stride.detects n) (len : z.length=Sample.width 3 n.size) :
    let R := (plan hm B).tree n
    R.accept z=false ∧ R.time z=Sample.fee 3 n.size+6*n.size+3+wait n ∧
      R.time z+1 < CM.V n.size := by
  have high := hm.trans big
  obtain ⟨eq,_,le⟩ := spec ho (larger high)
  have yes := eq.mpr hit
  have g := clock hm B
  have val : ((plan hm B).tree n).time z = Sample.fee 3 n.size+6*n.size+3+wait n := by
    rw [g.time n z len,price,ite_eq_right (not_lt.mpr big),ite_eq_left ho,ite_eq_left yes]
    omega
  refine ⟨(g.accepts n z len).trans ?_,val,?_⟩
  · simp [accepted,not_lt.mpr big,ho,yes]
  rw [val,wait]
  have := Stride.budget high le
  have := (Sample.small (by decide : 3≤32) high).1
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have : 2048*n.size ≤ n.size^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem whole (a : Escape 367 r n W) (big : M ≤ n.size) (len : z.length=Sample.width 3 n.size) :
    let R := (plan hm B).tree n
    R.accept z=false ∧ R.time z=Sample.fee 3 n.size+6*n.size+3+wait n ∧
      R.time z+1 < CM.V n.size := intercept hm B big a.1.odd a.2.2.2.2.2.1 len

end GapScan

end BitRace.Focus.Link
