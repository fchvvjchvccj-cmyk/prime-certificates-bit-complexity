import BitRace.Replay.ContinuationCost

/-! End-to-end reduction to a continuation on reached large odd inputs.
All other behavior, including finite lookup, the guard, its rejecting
branch and the complete generator retry account, is proved here. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Handoff
variable {K M Q : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

/-- Assemble any generator time proof with exact per-leaf verifier clocks.
In particular no prescribed sampling success rate is required here. -/
theorem assemble [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (m : 8*K ≤ M)
    (safe : J.Safe) (gen : ∀ b ≥ M, GenerateAll (J.core hk m).tree b)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → (J.core hk m).Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → (J.core hk m).Deadline n c) : D3.Frozen := by
  let B := J.core hk m
  have hc : Valid B.tree := by
    constructor
    · intro p hp
      by_cases tiny : p.size < M
      · let z := List.replicate (WordScan.width p.size) false
        have len : z.length = WordScan.width p.size := List.length_replicate
        refine ⟨z,(B.spec p z len).2.trans ?_⟩
        change J.answer p z = true
        rw [answer,ite_eq_left tiny,decide_eq_true hp]
      · exact Tree.success_of_credit (((B.tree p).pays_iff_credit _).mp
          (gen _ (by omega : M ≤ p.size) p hp rfl))
    · intro n z yes
      have hz := (B.leaf n z).mp (Tree.accepted_leaf yes)
      have ok := (B.spec n z hz).2.symm.trans yes
      refine ⟨?_,(WordScan.width_pos n.size).trans_eq hz.symm,
        hz.trans_le (Nat.le_of_succ_le (WordScan.width_budget n.size))⟩
      rcases lt_or_ge n.size M with tiny | large
      · change J.answer n z = true at ok
        rw [answer,ite_eq_left tiny] at ok
        exact of_decide_eq_true ok
      · obtain ⟨live,yes'⟩ := (J.core_yes hk m large hz).mp ok
        exact safe n z live yes'
  obtain ⟨k,e',entry⟩ := Replay.addresses B.plan.start
  let P := B.plan.candidate e' entry hc
  have hf : EF.GeneratorJob P := ⟨M, fun b hb => (B.plan.generator_iff e' entry hc b).mpr
    (gen b hb)⟩
  have he : E2 P.M a := ⟨M, fun p hp hs => (B.deadline_iff p a).mp
    (e2 p hp hs)⟩
  have hn : E3 P.M c := by
    refine ⟨M,fun n np hs w _ => ?_⟩
    obtain ⟨z,hz,le⟩ := (B.tree n).dominated w
    have len := (B.leaf n z).mp hz
    have time := e3 n np hs z len
    exact (Nat.succ_le_succ le).trans (((B.clocks n z len).1).trans_le time)
  apply frozen_of_E2_E3_F P (T := B.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) he hn
  obtain ⟨i,h⟩ := hf
  refine ⟨i,fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff P.M p.size).mp
    ((EF.generateAt_iff P p.size).mp (h p.size hs)) p hp rfl).le

theorem frozen [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K) (good : J.Covers) (safe : J.Safe)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Allow Q n c) : D3.Frozen := by
  have m : 8*K ≤ M := by omega
  exact J.assemble hk m safe (J.generator hk hm hq fits good e2)
    (fun p hp hs => J.charge hk m hq fits hs (e2 p hp hs))
    (fun n hn hs => J.charge hk m hq fits hs (e3 n hn hs))

theorem of_margin [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K) (good : J.Covers) (safe : J.Safe)
    (time : ∀ n : ℕ, M ≤ n.size → J.Slope Q n) : D3.Frozen := by
  apply J.frozen (Q := Q) (a := 0) (c := 0) hk (by omega) hq fits good safe
  · exact fun p _ hs => J.of_slope (by omega) (time p hs)
  · exact fun n _ hs => J.of_slope (by omega) (time n hs)

/-- A concrete example of the allowance. For K=16384 the continuation
can spend up to 15/23 of b² on every reached word. -/
theorem block_16384 {e : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} [Fintype S] (J : Job e d M S)
    (hm : 131072 ≤ M) (good : J.Covers) (safe : J.Safe)
    (time : ∀ n z, reached 16384 M n z → 23 * J.steps n z ≤ 15*n.size^2) :
    D3.Frozen := by
  apply J.of_margin (Q := 69) le_rfl (by omega) (by decide) (by decide) good safe
  intro n _ z live
  have := time n z live
  omega

end BitRace.Dispatch.Job
