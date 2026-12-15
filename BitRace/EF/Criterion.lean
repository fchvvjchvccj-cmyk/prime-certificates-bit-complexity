import BitRace.EF.Criterion.Transfers
import BitRace.EF.Criterion.OddRoute
import BitRace.EF.Criterion.Zoom
import BitRace.EF.Criterion.Late
import BitRace.EF.Criterion.Coverage
import BitRace.EF.Criterion.Executable
import BitRace.EF.Criterion.MontLive
import BitRace.EF.Criterion.Tags
import BitRace.EF.Criterion.ChainBudget
import BitRace.EF.Criterion.Cluster
import BitRace.EF.Criterion.Slim
import BitRace.EF.Criterion.SingleDecision
import BitRace.EF.Criterion.RowCode

/-! E0a 的公开入口。含阶判据、余类包、短随机选择、重试归约、分块乘积、模幂轨迹和自适应共享幂和有条件的存取下界。 -/

namespace BitRace.EF.Criterion

/-- 重放版只用 E2 和 F。在叶后追加超预算尾串可直接得到同价拒绝轨迹，
    这里不要求生成机输出一定等于随机带。 -/
theorem must_escape_replay {P : Candidate} {t : ℕ → Bits → ℕ}
    (hr : ReplayTiming P.M t) (he : PrimeRejectJob P) (hf : GeneratorJob P) :
    ∃ start, ∀ m ≥ start, ∀ (B : Book m) (A : Finset ℕ), A.card ≤ 2 ^ m →
      (∀ a ∈ A, a < 2 ^ (128 * m)) →
      ∃ p ∈ primesAt (128 * m), ∃ z ∈ P.M.ok p, ∃ d : Bits,
        (P.M.ans p (z ++ d)).1 = false ∧ P.M.v p (z ++ d) = t p z + 1 ∧
        ¬ Stored B A p (P.M.g p z) 0 ∧ ¬ Stored B A p (t p z + 1) 0 := by
  obtain ⟨e, he⟩ := he
  obtain ⟨f, hf⟩ := hf
  refine ⟨max 64 (max e f), ?_⟩
  intro m hm B A hA ha
  have hm' : 64 ≤ m := by omega
  obtain ⟨p, hp, ho⟩ := outside hm' B hA ha
  have hard := outside_hard hm' hp ho
  obtain ⟨hp', hs⟩ := mem_primesAt.mp hp
  obtain ⟨z, hz, ht⟩ := cheap_success (P := P) (hf (128 * m) (by omega)) hp' hs
  let d := List.replicate (budget p.size + 1) false
  have hno : (P.M.ans p (z ++ d)).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hl := ((P.verifier p (z ++ d)).2.2 h).2.2
    simp [d] at hl
    omega
  have htime := hr.full p z (Finset.mem_filter.mp hz).1 d
  have hv := he (128 * m) (by omega) p (z ++ d) hs ⟨hp', hno⟩
  rw [htime] at hv
  exact ⟨p, hp, z, hz, d, hno, htime, no_storage hm' hard ht,
    no_storage hm' hard (hv.trans_le (CM.V_le_U _))⟩

end BitRace.EF.Criterion
