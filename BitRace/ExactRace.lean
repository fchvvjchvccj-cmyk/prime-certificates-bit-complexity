import BitRace.Replay.ExactWindow

/-! Exact continuation interface. The generator proof can either use
the full retry calculation or rely on high-order coverage and E2. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

theorem from_remaining {a : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (cover : J.Covers)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a) :
    ∀ b ≥ M, GenerateAll (J.core hk (by omega)).tree b := by
  intro b hb p hp hs
  subst b
  have m : 8*K ≤ M := by omega
  let C := J.core hk m
  apply OrderSample.pays_of_rare (a := a) (by omega) _ _ (J.rare hk m hp hb cover)
  · exact fun z hz => ((C.leaf p z).mp hz).trans_le (WordScan.width_small (by omega))
  · intro z hz
    have len := (C.leaf p z).mp hz
    rw [(C.clocks p z len).1]
    exact (J.exact_deadline hk m hb a).mpr (e2 p hp hb) z len

theorem from_exact_retry [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : J.Safe)
    (gen : ∀ p : ℕ, p.Prime → M ≤ p.size →
      let t := (J.core hk hm).tree p
      (fixed K p.size : ℚ) + (∑ z ∈ t.leaves, weight z * J.charged p z)
        + (CM.U p.size : ℚ)*(t.bad.sum weight) < CM.U p.size)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : D3.Frozen := by
  refine J.assemble (a := a) (c := c) hk hm safe ?_
    (fun p hp hb => (J.exact_deadline hk hm hb a).mpr (e2 p hp hb))
    (fun n hn hb => (J.exact_deadline hk hm hb c).mpr (e3 n hn hb))
  intro b hb p hp hs
  subst b
  exact (J.exact_retry hk hm hp hb).mpr (gen p hp hb)

theorem from_exact_time [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (cover : J.Covers) (safe : J.Safe)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : D3.Frozen := by
  have m : 8*K ≤ M := by omega
  exact J.assemble (a := a) (c := c) hk m safe (J.from_remaining hk hm cover e2)
    (fun p hp hb => (J.exact_deadline hk m hb a).mpr (e2 p hp hb))
    (fun n hn hb => (J.exact_deadline hk m hb c).mpr (e3 n hn hb))

end BitRace.Dispatch.Job
