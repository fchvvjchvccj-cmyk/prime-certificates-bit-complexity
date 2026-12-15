import BitRace.Replay.OctantProfit

/-! 允许两种风险水平、晚失败及固定加性误差的联合接口。
    原两档充分条件分别蕴含新条件，实际表和选择树不变。 -/

namespace BitRace.Octant.Trial

open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Finset
variable {S : Type} {K M n p s k c : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} (T : Trial e hk f M S)

theorem upgrade (large : 16384 ≤ K) (big : 8*K ≤ M) (hb : M ≤ p.size)
    (ready : T.Ready p) (c : ℕ) : T.AllowLate p ∧ T.MissDue p c := by
  constructor
  · rcases ready with ⟨risk,lim⟩|⟨risk,lim⟩
    · left
      exact ⟨risk,fun z l s _ => (lim z l s).trans (by omega)⟩
    · right
      exact ⟨risk,fun z l s _ => (lim z l s).trans (by omega)⟩
  · have due := (T.deadline large big hb 0).mp (T.prime_budget large big hb ready)
    intro z live picked _
    have := due z live picked
    omega

theorem late_frozen [Fintype S] {a c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M) (ha : a≤M)
    (ok : T.Safe) (valid : ∀ p : ℕ, p.Prime → M ≤ p.size → T.AllowLate p ∧ T.MissDue p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : D3.Frozen := by
  let J := T.job large big
  apply J.assemble (a := a) (c := c) large big (T.safe large big ok)
  · intro b hb p hp hs
    subst b
    obtain ⟨fast,late⟩ := valid p hp hb
    exact T.pays_late large big hp hb (ha.trans hb) fast late
  · intro p hp hb
    obtain ⟨fast,late⟩ := valid p hp hb
    exact (J.exact_deadline large big hb a).mpr
      ((T.deadline large big hb a).mpr (T.due_of_miss large big hb fast late))
  · intro n hn hb
    exact (J.exact_deadline large big hb c).mpr ((T.deadline large big hb c).mpr (e3 n hn hb))

end BitRace.Octant.Trial
