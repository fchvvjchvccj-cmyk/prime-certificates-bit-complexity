import BitRace.Replay.PowerGraph

/-! A cost test for the actual weighted retry tree. A pure full
scan fails even when the certificate graph depends on the word. -/
namespace BitRace.PowerClass.Lower
open Sign Replay Finset
variable {n w : ℕ}

def Visit (n steps : ℕ) :=
  ∃ (m t e : ℕ) (S : Stock m) (G : Network m),
    G.Valid n t S ∧ Limited n e G ∧ 0 < e ∧ 2 ∣ e ∧ End n G.base ∧
      20*n.size.size*e ≤ n.size ∧ period n G.base ≤ steps

theorem visit_cost (odd : Odd n) (hb : 131072 ≤ n.size) (exp : Visit n w) :
    CM.U n.size+2*n.size < w ∧ CM.V n.size+2*n.size < w := by
  obtain ⟨_,_,_,_,_,ok,limit,pos,even,job,small,scan⟩ := exp
  obtain ⟨_,_,u,v⟩ := barrier odd ok limit pos even job hb small
  exact ⟨u.trans_le scan,v.trans_le scan⟩

theorem no_retry (odd : Odd n) (hb : 131072 ≤ n.size) (T : Tree)
    (visits : ∀ z ∈ T.good, Visit n (T.cost z)) : ¬ T.Pays n.size := by
  have good : T.good.sum (fun z => weight z * ((CM.U n.size:ℚ) - T.cost z)) ≤ 0 := by
    apply sum_nonpos
    intro z hz
    have bound : CM.U n.size ≤ T.cost z :=
      (Nat.le_add_right _ (2*n.size)).trans (visit_cost odd hb (visits z hz)).1.le
    exact mul_nonpos_of_nonneg_of_nonpos (EF.weight_pos z).le
      (sub_nonpos.mpr (Nat.cast_le.mpr bound))
  have bad : 0 ≤ T.failed :=
    sum_nonneg fun z _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)
  intro ok
  exact ((Tree.pays_iff _ _).mp ok).not_ge (good.trans bad)

open Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem no_due (T : Engine e d (Brief.keep K) M (Sample.width 1) S)
    (hb : 131072 ≤ n.size) (small : c ≤ n.size) (z : Bits)
    (hit : Scalar.Active K M n z) (visit : Visit n (T.steps n z)) :
    ¬T.Due (Sample.fee 1) n c := by
  intro ok
  have cost := (visit_cost hit.2.1 hb visit).2
  have due := ok z hit
  change Sample.fee 1 n.size + Engine.pack K n.size (Sample.width 1 n.size) +
    T.steps n z + 1 ≤ CM.V n.size + c at due
  omega

end BitRace.PowerClass.Lower
