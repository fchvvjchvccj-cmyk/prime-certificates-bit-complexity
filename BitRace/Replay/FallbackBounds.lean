import BitRace.Replay.FallbackPair

/-! The compiler's only extra cost on a missed prime is the work done
after the shared prefix, relative to the slower of the two direct tests. -/
namespace BitRace.Replay.Fallback.Scheme

variable {S : Type} {k h : ℕ} (D : Scheme S)
  (e : Label S ≃ Fin (k+1)) (v : Addr S ≃ Fin (h+1))
  (entry : e (enter none D.q) = 0) (start : v (active D.q) = 0)

/-- Neither the shared prefix nor the work of a direct second test
needs to be charged twice. W is measured from the actual residual state. -/
def MissBudget : Prop := EventuallyPrime fun p => D.left p = false →
  D.L p + D.W p ≤ max (D.L p) (D.R p) + CM.gap p.size + 1

/-- One simple way to discharge the entire miss budget. -/
theorem miss_of_linear (work : EventuallyPrime fun p => D.left p = false →
    D.L p + D.W p ≤ max (D.L p) (D.R p) + 2 * p.size - 124) : D.MissBudget := by
  obtain ⟨m, hw⟩ := work
  refine ⟨max m 65, fun p hp hs miss => ?_⟩
  have h := hw p hp (by omega) miss
  have := (CM.gap_bounds (b := p.size) (by omega)).1
  omega

/-- One trailing bit beyond either path forces a rejection at the same
clock. Both rejecting probes always fit the verifier's static budget. -/
theorem probe (n : ℕ) (d : Bool) :
    ((D.plan.machine v).ans n [d, false]).1 = false ∧
    (D.plan.machine v).v n [d, false] = D.A n + (if d then D.R n else D.L n) + 3 := by
  have mem : [d] ∈ (D.tree n).leaves := by cases d <;> simp
  obtain ⟨same, reject⟩ := Tree.extend_leaf mem [false]
  change (D.tree n).accept ([d] ++ [false]) = false ∧ (D.tree n).time ([d] ++ [false]) + 1 = _
  rw [same, reject]
  exact ⟨by simp, D.time n d⟩

/-- For this verifier it is enough to test the two rejected words 00 and 10.
The result is exact, including all other malformed inputs. -/
theorem two_probes (n limit : ℕ) :
    (∀ c : Bits, c.length ≤ budget n.size → (D.plan.machine v).v n c < limit) ↔
    ∀ d : Bool, D.A n + (if d then D.R n else D.L n) + 3 < limit := by
  constructor
  · intro check d
    rw [← (D.probe v n d).2]
    exact check _ (by simp [budget]; omega)
  · intro bound c _
    obtain ⟨z, hz, le⟩ := (D.tree n).dominated c
    apply lt_of_le_of_lt (Nat.succ_le_succ le)
    rw [leaves, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [Nat.succ_eq_add_one, D.time]; exact bound false
    · rw [Nat.succ_eq_add_one, D.time]; exact bound true

def peak (n : ℕ) := D.A n + max (D.L n) (D.R n) + 3

/-- Unused verifier budget after paying the most expensive admissible run. -/
def slack (n : ℕ) := CM.V n.size - 1 - D.peak n

/-- A missed first test need only pay for the excess over the *longer*
of the direct tests. This is necessary and sufficient under E2. -/
theorem exact_room {p : ℕ} (hb : 65 ≤ p.size) (check : D.peak p < CM.V p.size) :
    D.cost p < CM.U p.size ↔
      (D.left p = false → D.L p + D.W p ≤
        max (D.L p) (D.R p) + CM.gap p.size + 1 + D.slack p) := by
  have gap := CM.U_eq_V_add_gap p.size
  have lt := CM.V_lt_U hb
  unfold slack
  unfold peak at check ⊢
  unfold cost
  cases h : D.left p <;> simp <;> omega

theorem peak_of_E2 {p : ℕ}
    (pr : ∀ c : Bits, c.length ≤ budget p.size →
      ((D.plan.machine v).ans p c).1 = false → (D.plan.machine v).v p c < CM.V p.size) :
    D.peak p < CM.V p.size := by
  have tests (d : Bool) : D.A p + (if d then D.R p else D.L p) + 3 < CM.V p.size := by
    obtain ⟨bad, eq⟩ := D.probe v p d
    rw [← eq]
    exact pr _ (by simp [budget]; omega) bad
  have h0 : D.A p + D.L p + 3 < CM.V p.size := tests false
  have h1 : D.A p + D.R p + 3 < CM.V p.size := tests true
  unfold peak
  omega

theorem generator_iff :
    EF.GeneratorJob (D.candidate e v entry start) ↔
      EventuallyPrime (fun p => D.cost p < CM.U p.size) := by
  let C := D.candidate e v entry start
  constructor
  · rintro ⟨m, win⟩
    refine ⟨m, fun p hp hs => ?_⟩
    have h := (Integration.generatorBound_iff C.M p.size).mp
      ((EF.generateAt_iff C p.size).mp (win p.size hs)) p hp rfl
    change (D.pair e v).G p < (CM.U p.size : ℚ) at h
    rw [D.expected e v hp] at h
    exact Nat.cast_lt.mp h
  · rintro ⟨m, win⟩
    refine ⟨m, fun b hb => (EF.generateAt_iff C b).mpr ?_⟩
    apply (Integration.generatorBound_iff C.M b).mpr
    intro p hp hs
    subst b
    change (D.pair e v).G p < (CM.U p.size : ℚ)
    rw [D.expected e v hp]
    exact Nat.cast_lt.mpr (win p hp hb)

/-- E2 suffices together with the post-prefix bound. No E3 or E1 assumption
is used in this proof of F. -/
theorem generator_of_E2 (e2 : PrimeRejections (D.plan.machine v)) (miss : D.MissBudget) :
    EF.GeneratorJob (D.candidate e v entry start) := by
  obtain ⟨m, hm⟩ := e2
  obtain ⟨j, hj⟩ := miss
  apply (D.generator_iff e v entry start).mpr
  refine ⟨max 65 (max m j), fun p hp hs => ?_⟩
  have check := D.peak_of_E2 v (p := p) (hm p.size (by omega) p hp rfl)
  apply (D.exact_room (by omega : 65 ≤ p.size) check).mpr
  exact fun h => le_trans (hj p hp (by omega) h) (Nat.le_add_right _ _)

/-- Exact cost in the first-stage split. The failure-work allowance can
be zero because the two internal tests form a single successful attempt. -/
def envelope : Bounds where
  rate := fun _ => 1
  success := fun p => D.cost p
  failure := fun _ => 0

theorem all_parts :
    F1 (D.candidate e v entry start) D.envelope ∧
    F2 (D.candidate e v entry start) D.envelope ∧
    F3 (D.candidate e v entry start) D.envelope := by
  refine ⟨⟨0, fun p hp _ => (D.probability_one e v hp).1.ge⟩, ⟨0, ?_⟩,
    ⟨0, fun p hp _ => (D.probability_one e v hp).2.le⟩⟩
  intro p hp _
  change successWork (D.pair e v) p ≤ successMass (D.pair e v) p * (D.cost p : ℚ)
  rw [(D.probability_one e v hp).1, one_mul, successWork, D.success_leaves e v hp,
    Finset.sum_singleton, show weight [] = 1 from OneBit.weight_nil, one_mul]
  exact le_rfl

include start in
theorem frozen_of_E23 (e2 : PrimeRejections (D.plan.machine v))
    (e3 : Nonprimes (D.plan.machine v)) (miss : D.MissBudget) [Fintype S] : D3.Frozen := by
  obtain ⟨_, e', he⟩ := zero_entry D.q
  have ve := (verifier_iff_E23 D.plan v start D.valid).mpr ⟨e2, e3⟩
  exact EF.frozen_of_jobs ((D.verifier_unchanged e' v he start).mpr ve)
    (D.generator_of_E2 e' v he start e2 miss)

end BitRace.Replay.Fallback.Scheme
