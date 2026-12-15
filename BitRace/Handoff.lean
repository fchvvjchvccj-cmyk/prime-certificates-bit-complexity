import BitRace.Budget

/-! Common three-part handoff for the E0a/E3 and E2/F teams. At no point
can two different candidates supply the two sides of the comparison. -/
namespace BitRace.Handoff

open StackSaving

/-- For a generic verifier include *all* prime inputs, accepting or rejecting. -/
def PrimeTime (M : Machines) (c : ℕ) : Prop :=
  ∃ i, ∀ p : ℕ, p.Prime → i ≤ p.size → ∀ w : Bits, w.length ≤ budget p.size →
    M.v p w ≤ CM.V p.size + c

/-- For a replay verifier it suffices to bound rejected strings on prime inputs. -/
def E2 (M : Machines) (c : ℕ) : Prop :=
  ∃ i, ∀ p : ℕ, p.Prime → i ≤ p.size → ∀ w : Bits, w.length ≤ budget p.size →
    (M.ans p w).1 = false → M.v p w ≤ CM.V p.size + c

def E3 (M : Machines) (c : ℕ) : Prop :=
  ∃ j, ∀ n : ℕ, ¬ n.Prime → j ≤ n.size → ∀ w : Bits, w.length ≤ budget n.size →
    M.v n w ≤ CM.V n.size + c

/-- Glue distinct thresholds and constants without adding time to the program. -/
theorem weakE {M : Machines} {a b : ℕ} (pr : PrimeTime M a) (co : E3 M b) :
    WeakE M (max a b) := by
  obtain ⟨i, hi⟩ := pr
  obtain ⟨j, hj⟩ := co
  refine ⟨max i j, fun n hn w hw => ?_⟩
  by_cases hp : n.Prime
  · exact (hi n hp (by omega) w hw).trans (Nat.add_le_add_left (le_max_left _ _) _)
  · exact (hj n hp (by omega) w hw).trans (Nat.add_le_add_left (le_max_right _ _) _)

theorem frozen_iff_team :
    D3.Frozen ↔ ∃ (P : EF.Candidate) (a b c : ℕ),
      PrimeTime P.M a ∧ E3 P.M b ∧ WeakF P.M c := by
  rw [frozen_iff_fixed_slack]
  constructor
  · rintro ⟨P, a, b, ⟨i, he⟩, hf⟩
    exact ⟨P, a, a, b, ⟨i, fun p _ => he p⟩, ⟨i, fun n _ => he n⟩, hf⟩
  · rintro ⟨P, a, b, c, pr, co, hf⟩
    exact ⟨P, max a b, c, weakE pr co, hf⟩

/-- Both the original and transformed generators can share these equations. -/
def Replays (M : Machines) (T : ℕ → Replay.Tree) : Prop :=
  ∀ n w, (M.ans n w).1 = (T n).accept w ∧ M.v n w = (T n).time w + 1

/-- If a successful leaf had length at least the budget, its shorter
rejecting prefix alone would exceed V+c. This handles even a positive slack. -/
theorem primeTime_of_E2 {M : Machines} {T : ℕ → Replay.Tree} {c : ℕ}
    (replay : Replays M T) (reject : E2 M c) : PrimeTime M c := by
  obtain ⟨i, h⟩ := reject
  refine ⟨max i (max 65 c), fun p hp hs w _ => ?_⟩
  have cap : CM.V p.size + c ≤ budget p.size := by
    have h₁ := (CM.V_le_U p.size).trans (CM.U_le_square (by omega))
    have h₂ : c ≤ p.size := by omega
    unfold budget
    nlinarith
  have reject' (z : Bits) (hz : z.length ≤ budget p.size) (fail : (T p).accept z = false) :
      (T p).time z + 1 ≤ CM.V p.size + c := by
    rw [← (replay p z).2]
    exact h p hp (by omega) z hz ((replay p z).1.trans fail)
  rw [(replay p w).2]
  obtain ⟨z, hz, le⟩ := (T p).dominated w
  apply le_trans (Nat.succ_le_succ le)
  by_cases len : z.length < budget p.size
  · obtain ⟨eq, bad⟩ := Replay.Tree.extend_leaf hz [false]
    rw [← eq]
    exact reject' _ (by simp; omega) (by simp [bad])
  · let m := budget p.size - 1
    have pos : 0 < budget p.size := by unfold budget; omega
    have short : (z.take m).length = m := by
      rw [List.length_take, min_eq_left (by unfold m; omega)]
    have ne : z.take m ≠ z := by
      intro eq
      have he := congrArg List.length eq
      unfold m at *
      omega
    have bad := (Replay.Tree.truncated hz (List.take_prefix m z) ne).2
    have slow := Replay.Tree.take_time hz m
    have fast := reject' (z.take m) (by rw [short]; exact Nat.sub_le _ _) bad
    unfold m at *
    omega

theorem frozen_of_E2_E3_F (P : EF.Candidate) {T : ℕ → Replay.Tree} {a b c : ℕ}
    (replay : Replays P.M T) (e2 : E2 P.M a) (e3 : E3 P.M b) (hf : WeakF P.M c) :
    D3.Frozen :=
  frozen_iff_team.mpr ⟨P, a, b, c, primeTime_of_E2 replay e2, e3, hf⟩

/-- If both estimates leave the logarithmic corrections unused, the same
unmodified pair already wins after increasing the bit threshold. -/
theorem same_pair_of_affine (P : EF.Candidate) {m C : ℕ}
    (gen : ∀ p : ℕ, p.Prime → m ≤ p.size →
      3 * P.M.G p ≤ 2 * (p.size : ℚ)^2 + 15 * p.size + C)
    (ver : ∀ (n : ℕ) (w : Bits), m ≤ n.size → w.length ≤ budget n.size →
      3 * P.M.v n w ≤ 2 * n.size^2 + 9 * n.size + C) :
    ∃ b₀, MeetsTarget P.M b₀ := by
  let r := (9314 + C) / 18
  let b₀ := max 65 (max m (2^r + 4))
  refine ⟨b₀, (Integration.target_iff_speed (le_max_left _ _) P.generator P.verifier).mpr ?_⟩
  intro b hb
  have h : m ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have low : 2^r + 4 ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have log : r < (b-4).size := Nat.lt_size.mpr (by omega)
  unfold r at log
  obtain ⟨g, v⟩ := CM.envelope_le b
  unfold CM.genEnvelope at g
  unfold CM.verEnvelope at v
  constructor
  · apply (Integration.generatorBound_iff P.M b).mpr
    intro p hp hs
    have upper := gen p hp (hs.symm ▸ h)
    rw [hs] at upper
    have lt : 2 * b^2 + 15 * b + C < 3 * CM.U b := by omega
    have lt' : 2 * (b : ℚ)^2 + 15 * b + C < 3 * (CM.U b : ℚ) := by exact_mod_cast lt
    linarith only [lt', upper]
  · apply (Integration.verifierBound_iff P.M b).mpr
    intro n w hs hw
    subst b
    have upper := ver n w h hw
    omega

namespace TwoTests

open Replay.Fallback

variable {S : Type} {k h : ℕ} (D : Scheme S) (g : Label S ≃ Fin (k+1))
  (v : Replay.Addr S ≃ Fin (h+1))

/-- One bound on missed primes. The slope 2 and any fixed offset C
are now allowed, with no explicit dependence on the CM path. -/
def LinearMiss (C : ℕ) := Replay.EventuallyPrime fun p => D.left p = false →
  D.L p + D.W p ≤ max (D.L p) (D.R p) + 2 * p.size + C

theorem F_from_E2 {a C : ℕ} (e2 : E2 (D.plan.machine v) a) (miss : LinearMiss D C) :
    WeakF (D.pair g v) (a+C+124) := by
  obtain ⟨i, hi⟩ := e2
  obtain ⟨j, hj⟩ := miss
  refine ⟨max 65 (max i j), fun p hp hs => ?_⟩
  have path (d : Bool) :
      D.A p + (if d then D.R p else D.L p) + 3 ≤ CM.V p.size + a := by
    obtain ⟨bad, eq⟩ := D.probe v p d
    rw [← eq]
    exact hi p hp (by omega) _ (by simp [budget]; omega) bad
  have l : D.A p + D.L p + 3 ≤ CM.V p.size + a := path false
  have r : D.A p + D.R p + 3 ≤ CM.V p.size + a := path true
  have gap := (CM.gap_bounds (b := p.size) (by omega)).1
  have hu := CM.U_eq_V_add_gap p.size
  dsimp only
  rw [D.expected g v hp]
  have time : D.cost p ≤ CM.U p.size + (a+C+124) := by
    unfold Scheme.cost
    cases h0 : D.left p
    · have lim := hj p hp (by omega) h0
      simp
      omega
    · simp
      omega
  exact_mod_cast time

/-- The verifier team can keep its original replay code, even with its
own two additive constants. The compiled generator has no external retries. -/
theorem frozen [Fintype S] (start : v (Replay.active D.q) = 0) {a b C : ℕ}
    (e2 : E2 (D.plan.machine v) a) (e3 : E3 (D.plan.machine v) b)
    (miss : LinearMiss D C) : D3.Frozen := by
  obtain ⟨_, g, hg⟩ := zero_entry D.q
  exact frozen_of_E2_E3_F (D.candidate g v hg start) (T := D.tree)
    (fun _ _ => ⟨rfl, rfl⟩) e2 e3 (F_from_E2 D g v e2 miss)

/-- Disjoint work tapes or full restoration suffice to obtain W=R. -/
theorem frozen_of_short [Fintype S] (D : Fork S) (frame : D.Framed)
    {m a b C : ℕ}
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size →
      D.A p + max (D.L p) (D.R p) + 3 ≤ CM.V p.size + a)
    (e3 : ∀ n : ℕ, ¬n.Prime → m ≤ n.size →
      D.A n + max (D.L n) (D.R n) + 3 ≤ CM.V n.size + b)
    (cheap : ∀ p : ℕ, p.Prime → m ≤ p.size → D.left p = false →
      min (D.L p) (D.R p) ≤ 2 * p.size + C) : D3.Frozen := by
  obtain ⟨T, eq, same⟩ := D.resume_same frame
  subst D
  obtain ⟨_, w, hw⟩ := Replay.addresses T.q
  have lift (n c : ℕ) (cost : T.A n + max (T.L n) (T.R n) + 3 ≤ CM.V n.size + c)
      (z : Bits) (hz : z.length ≤ budget n.size) :
      (T.plan.machine w).v n z ≤ CM.V n.size + c := by
    apply Nat.le_of_lt_succ
    apply (T.two_probes w n _).mpr _ z hz
    intro d
    split <;> omega
  refine frozen T w hw (a := a) (b := b) (C := C)
    ⟨m, fun p hp hs z hz _ => lift p a (e2 p hp hs) z hz⟩
    ⟨m, fun n hn hs => lift n b (e3 n hn hs)⟩ ⟨m, ?_⟩
  intro p hp hs miss
  have short := cheap p hp hs miss
  rw [same]
  omega

end TwoTests
end BitRace.Handoff
