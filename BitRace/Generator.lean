import BitRace.Replay.FallbackFrame
import BitRace.Replay.FallbackExample

/-! Generator-side endpoint. The claims are about the same compiled pair
and give the exact remaining inequality when the E team supplies E2. -/
namespace BitRace.Replay.Fallback.Scheme

variable {S : Type} {k h : ℕ} (D : Scheme S)
  (e : Label S ≃ Fin (k+1)) (v : Addr S ≃ Fin (h+1))
  (entry : e (enter none D.q) = 0) (start : v (active D.q) = 0)

/-- Amount of work payable on a prime where the first test misses. -/
def Room : Prop := EventuallyPrime fun p => D.left p = false →
  D.L p + D.W p ≤ max (D.L p) (D.R p) + CM.gap p.size + 1 + D.slack p

/-- F is now a cost inequality on missed primes only. It is exact, allowing
unused verifier steps. It does not follow from mere polynomial time. -/
theorem generator_iff_room (e2 : PrimeRejections (D.plan.machine v)) :
    EF.GeneratorJob (D.candidate e v entry start) ↔ D.Room := by
  obtain ⟨m, hm⟩ := e2
  have point (p : ℕ) (hp : p.Prime) (hs : max 65 m ≤ p.size) :=
    D.exact_room (p := p) (by omega) (D.peak_of_E2 v (hm p.size (by omega) p hp rfl))
  rw [D.generator_iff e v entry start]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨max (max 65 m) j, fun p hp hs =>
      (point p hp (by omega)).mp (hj p hp (by omega))⟩
  · rintro ⟨j, hj⟩
    exact ⟨max (max 65 m) j, fun p hp hs =>
      (point p hp (by omega)).mpr (hj p hp (by omega))⟩

/-- No random retries. The envelope in F1–F3 is balanced precisely when
the deterministic, actually charged cost is below U. -/
theorem balanced_iff :
    Balanced D.envelope ↔ EventuallyPrime (fun p => D.cost p < CM.U p.size) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, fun p hp hs => Nat.cast_lt.mp (hm p hp hs).2.1⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun p hp hs => ?_⟩
    have ht : (D.cost p : ℚ) < CM.U p.size := Nat.cast_lt.mpr (hm p hp hs)
    exact ⟨zero_lt_one, ht, mul_pos zero_lt_one (sub_pos.mpr ht)⟩

include start in
/-- The same exact room condition is sufficient to hand off a frozen proof. -/
theorem frozen_of_room [Fintype S] (e2 : PrimeRejections (D.plan.machine v))
    (e3 : Nonprimes (D.plan.machine v)) (room : D.Room) : D3.Frozen := by
  obtain ⟨_, g, hg⟩ := zero_entry D.q
  have he := (verifier_iff_E23 D.plan v start D.valid).mpr ⟨e2, e3⟩
  exact EF.frozen_of_jobs ((D.verifier_unchanged g v hg start).mpr he)
    ((D.generator_iff_room g v hg start e2).mpr room)

/-- Only these two rejected words are needed on prime inputs for E2. -/
theorem prime_rejections_iff :
    PrimeRejections (D.plan.machine v) ↔ EventuallyPrime (fun p => D.peak p < CM.V p.size) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, fun p hp hs => D.peak_of_E2 v (hm p.size hs p hp rfl)⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun b hb p hp hs c hc _ => ?_⟩
    subst b
    have bound := hm p hp hb
    unfold peak at bound
    apply (D.two_probes v p (CM.V p.size)).mpr _ c hc
    intro d
    split <;> omega

/-- With E2, a direct resumption reduces the comparison to the shorter
test, even if that test is the *second* one. -/
theorem generator_iff_shorter (same : ∀ n, D.left n = false → D.W n = D.R n)
    (e2 : PrimeRejections (D.plan.machine v)) :
    EF.GeneratorJob (D.candidate e v entry start) ↔
      EventuallyPrime (fun p => D.left p = false →
        min (D.L p) (D.R p) ≤ CM.gap p.size + 1 + D.slack p) := by
  rw [D.generator_iff_room e v entry start e2]
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m, fun p hp hs fail => ?_⟩
    have room := h p hp hs fail
    rw [same p fail] at room
    omega
  · rintro ⟨m, h⟩
    refine ⟨m, fun p hp hs fail => ?_⟩
    have short := h p hp hs fail
    rw [same p fail]
    omega

/-- At the last legal verifier step, the 2048-bit line is exact.
Branch times count nonhalting post-fork steps. -/
theorem boundary_2048 {p : ℕ} (hs : p.size = 2048) (miss : D.left p = false)
    (same : D.W p = D.R p) (full : D.peak p = 2804027) :
    D.cost p < CM.U p.size ↔ min (D.L p) (D.R p) ≤ 4047 := by
  have v : CM.V p.size = 2804028 := hs.symm ▸ CM.costs_2048.2.1
  have g : CM.gap p.size = 4046 := hs.symm ▸ CM.costs_2048.2.2
  rw [D.exact_room (p := p) (by omega) (by omega), slack, v, g, full, same]
  constructor
  · intro h
    have := h miss
    omega
  · intro h _
    omega

/-- A uniform affine saving below slope two, at any fixed rational
distance 1/k, is enough. C may include fixed dispatch overheads.
The resulting bit threshold is explicit. -/
theorem miss_of_slope {k C m : ℕ} (hk : 0 < k)
    (cheap : ∀ p : ℕ, p.Prime → m ≤ p.size → D.left p = false →
      k * (D.L p + D.W p) + p.size ≤
        k * max (D.L p) (D.R p) + 2 * k * p.size + C) : D.MissBudget := by
  apply D.miss_of_linear
  refine ⟨max m (124 * k + C), fun p hp hs fail => ?_⟩
  have bound := cheap p hp (by omega) fail
  have wide : 124 * k + C ≤ p.size := by omega
  have scaled : k * (D.L p + D.W p + 124) ≤
      k * (max (D.L p) (D.R p) + 2 * p.size) := by
    linarith only [bound, wide]
  have h := Nat.le_of_mul_le_mul_left scaled hk
  omega

/-- Compared with the direct verifier, only the extra suffix work
needs a separate proof on an input which missed the first test. -/
theorem generator_of_slope {d C m : ℕ} (hd : 0 < d)
    (e2 : PrimeRejections (D.plan.machine v))
    (cheap : ∀ p : ℕ, p.Prime → m ≤ p.size → D.left p = false →
      d * (D.L p + D.W p) + p.size ≤
        d * max (D.L p) (D.R p) + 2 * d * p.size + C) :
    EF.GeneratorJob (D.candidate e v entry start) :=
  D.generator_of_E2 e v entry start e2 (D.miss_of_slope hd cheap)

end BitRace.Replay.Fallback.Scheme

namespace BitRace.Replay.Fallback.Fork

/-- With an isolation proof, only one of the two suffixes has to be cheap.
The cheaper branch and its identity may vary with the prime. -/
theorem frozen_of_one_linear_test {S : Type} [Fintype S] (D : Fork S)
    (frame : D.Framed) {m C : ℕ}
    (ver : ∀ n : ℕ, m ≤ n.size → D.A n + max (D.L n) (D.R n) + 3 < CM.V n.size)
    (short : ∀ p : ℕ, p.Prime → m ≤ p.size → D.left p = false →
       D.L p ≤ p.size + C ∨ D.R p ≤ p.size + C) : D3.Frozen := by
  apply D.frozen_of_frame frame ver
  refine ⟨max m (124+C), fun p hp hs fail => ?_⟩
  have lo := (CM.gap_bounds (b := p.size) (by omega)).1
  have le := short p hp (by omega) fail
  omega

end BitRace.Replay.Fallback.Fork
