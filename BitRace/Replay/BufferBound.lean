import BitRace.Replay.BufferSavings

/-! A fixed output queue suffices to remove many ties in the replay model.
This lemma does not make an input-dependent choice of buffer capacity. -/
namespace BitRace.Replay.Deferred

variable {S : Type} {k h : ℕ} (P : Plan S)
  (g : Label S 1 ≃ Fin (k+1)) (v : Addr S ≃ Fin (h+1))

/-- One saved write on every failure is enough for a strict inequality
when the old expected cost was equal and there is a nonzero miss chance. -/
theorem job_of_weak (hg : g (active P.start (empty 1)) = 0)
    (hv : v (Replay.active P.start) = 0) (valid : Valid P.tree)
    (weak : EventuallyPrime fun p => (P.machine v).G p ≤ CM.U p.size)
    (tie : EventuallyPrime fun p => (P.machine v).G p = CM.U p.size →
      (P.tree p).mass < 1) :
    EF.GeneratorJob (candidate P g v hg hv valid) := by
  obtain ⟨a, ha⟩ := weak
  obtain ⟨b, hb⟩ := tie
  let C := candidate P g v hg hv valid
  refine ⟨max a b, fun m hm => (EF.generateAt_iff C m).mpr ?_⟩
  apply (Integration.generatorBound_iff C.M m).mpr
  intro p hp hs
  subst m
  exact weak_to_strict P v g valid hp (ha p hp (by omega)) (hb p hp (by omega))

theorem frozen_of_weak [Fintype S] (hv : v (Replay.active P.start) = 0)
    (valid : Valid P.tree) (he : EF.VerifierJob (P.candidate v hv valid))
    (weak : EventuallyPrime fun p => (P.machine v).G p ≤ CM.U p.size)
    (tie : EventuallyPrime fun p => (P.machine v).G p = CM.U p.size →
      (P.tree p).mass < 1) : D3.Frozen := by
  obtain ⟨_, g, hg⟩ := entry 1 P.start
  exact EF.frozen_of_jobs ((verifier_unchanged P g v hg hv valid).mpr he)
    (job_of_weak P g v hg hv valid weak tie)

/-- The boundary case from the replay calculator, now a strict win with
one pending bit. These are conditional profile costs, not a primality test. -/
theorem boundary {p : ℕ} (valid : Valid P.tree) (hp : p.Prime)
    (hs : p.size = 2048) (half : (P.tree p).mass = 1 / 2)
    (old : (P.machine v).G p = CM.U p.size) :
    (pair P g v).G p = 2808073 := by
  have eq := one_bit_gain P v g valid hp
  rw [half, old, hs, CM.costs_2048.1] at eq
  norm_num at eq
  linarith

end BitRace.Replay.Deferred
