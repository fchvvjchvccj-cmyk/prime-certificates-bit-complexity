import BitRace.Replay.Preparation
import BitRace.Replay.Floor
import BitRace.Replay.Scan
import BitRace.Replay.Split
import BitRace.Replay.Timing

/-! Generator-side integration with the E2 / E3 split. No choice of a fast
primality algorithm is assumed by the compiler. -/
namespace BitRace.Replay

/-- One fixed controller, one address map, and independent eventual thresholds.
The replay-specific E2 + E3 theorem supplies all of E, including E1. -/
theorem frozen_of_E23_F123 {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start) = 0) (valid : Valid P.tree)
    (e2 : PrimeRejections (P.machine e)) (e3 : Nonprimes (P.machine e))
    (B : Bounds) (bal : Balanced B)
    (f1 : F1 (P.candidate e entry valid) B)
    (f2 : F2 (P.candidate e entry valid) B)
    (f3 : F3 (P.candidate e entry valid) B) : D3.Frozen :=
  EF.frozen_of_jobs ((verifier_iff_E23 P e entry valid).mpr ⟨e2, e3⟩)
    (generatorJob_of_parts _ B bal f1 f2 f3)

/-- The collaborator's length-unrestricted E2. The bound concerns rejected
certificates, including extensions of successful transcripts. -/
def AllPrimeRejections (M : Machines) : Prop :=
  ∃ e, ∀ b ≥ e, ∀ n : ℕ, n.Prime → n.size = b → ∀ c : Bits,
    (M.ans n c).1 = false → M.v n c < CM.V b

def AllNonprimes (M : Machines) : Prop :=
  ∃ e, ∀ b ≥ e, ∀ n : ℕ, ¬ n.Prime → n.size = b → ∀ c : Bits, M.v n c < CM.V b

/-- Both E2 conventions agree for the replay verifier at the job level.
The forward direction needs no assumption about the lengths of failed leaves. -/
theorem verifier_iff_all_E23 {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start) = 0) (valid : Valid P.tree) :
    EF.VerifierJob (P.candidate e entry valid) ↔
      AllPrimeRejections (P.machine e) ∧ AllNonprimes (P.machine e) := by
  constructor
  · rintro ⟨m, h⟩
    have fast (b : ℕ) (hb : max 65 m ≤ b) (n : ℕ) (hs : n.size = b) (c : Bits) :
        (P.machine e).v n c < CM.V b := by
      have hl := (P.verifier_iff e entry valid (b := b) (by omega)).mp (h b (by omega))
      obtain ⟨z, hz, le⟩ := (P.tree n).dominated c
      exact lt_of_le_of_lt (Nat.succ_le_succ le) (hl n hs z hz)
    exact ⟨⟨_, fun b hb n _ hs c _ => fast b hb n hs c⟩,
      ⟨_, fun b hb n _ hs c => fast b hb n hs c⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact (verifier_iff_E23 P e entry valid).mpr
      ⟨⟨u, fun b hb n hp hs c _ => hu b hb n hp hs c⟩,
       ⟨v, fun b hb n hp hs c _ => hv b hb n hp hs c⟩⟩

/-- Explicit lower and upper bounds on every proper prefix, independent
of E. The lower bound is not a consequence of the upper bound alone. -/
theorem cut_cost {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    {n : ℕ} {z c : Bits} (hz : z ∈ (P.machine e).Z n)
    (pre : c <+: z) (ne : c ≠ z) :
    (P.machine e).ans n c = (false, []) ∧
    c.length + 2 ≤ (P.machine e).v n c ∧ (P.machine e).v n c ≤ (P.tree n).time z := by
  change z ∈ (P.tree n).leaves at hz
  obtain ⟨upper, reject⟩ := Tree.truncated hz pre ne
  have lower := Tree.take_time hz c.length
  obtain ⟨d, rfl⟩ := pre
  rw [List.take_left] at lower
  exact ⟨congrArg (fun b => (b, ([] : Bits))) reject, Nat.succ_le_succ lower, upper⟩

/-- E2 by itself already controls every prime-input branch. In particular
one obtains the unrestricted E2 used in the verifier team's note. -/
theorem primeReject_iff_all {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1)) :
    PrimeRejections (P.machine e) ↔ AllPrimeRejections (P.machine e) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨max 65 u, fun b hb n hp hs c _ => ?_⟩
    have all := ((P.tree n).rejection_complete (b := b) (by omega)).mp
      (hu b (by omega) n hp hs)
    obtain ⟨z, hz, le⟩ := (P.tree n).dominated c
    exact lt_of_le_of_lt (Nat.succ_le_succ le) (all z hz)
  · rintro ⟨u, hu⟩
    exact ⟨u, fun b hb n hp hs c _ => hu b hb n hp hs c⟩

end BitRace.Replay
