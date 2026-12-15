import BitRace.Replay.OrderSample

/-! From a one-word order sampler to F. Every failed path is charged.
The analytic transfer uses only the rejected-prime verifier bound E2. -/
namespace BitRace.OrderSample

open Replay Handoff

/-- A failure probability below 1/(2b) leaves enough room for every bit of
a transcript of length at most b−2, even with fixed additive E2 overhead. -/
theorem pays_of_rare {t : Tree} {a b : ℕ} (large : 245 + 2*a ≤ b)
    (short : ∀ z ∈ t.leaves, z.length ≤ b - 2)
    (fast : ∀ z ∈ t.leaves, t.time z + 1 ≤ CM.V b + a)
    (risk : 2 * (b : ℚ) * (1 - t.mass) < 1) : t.Pays b := by
  have hb : 65 ≤ b := by omega
  let T := CM.V b + a + b - 3
  have step (z) (hz : z ∈ t.leaves) : (t.cost z : ℚ) ≤ T := by
    have hv := fast z hz
    have hl := short z hz
    have : t.cost z ≤ T := by unfold T Tree.cost; omega
    exact_mod_cast this
  have gap := (CM.gap_bounds hb).1
  have eq := CM.U_eq_V_add_gap b
  have linear : 2 * T + b < 2 * CM.U b := by unfold T; omega
  have inequality : (2 : ℚ) * T + b < 2 * CM.U b := by exact_mod_cast linear
  have up : (CM.U b : ℚ) ≤ (b : ℚ)^2 := by exact_mod_cast CM.U_le_square hb
  have pos : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have fail : 0 ≤ 1 - t.mass := by
    rw [← t.bad_mass]
    exact Finset.sum_nonneg (fun z _ => (EF.weight_pos z).le)
  have loss : 2 * (CM.U b : ℚ) * (1 - t.mass) < b := by
    nlinarith only [mul_lt_mul_of_pos_left risk pos, mul_le_mul_of_nonneg_right up fail]
  apply Tree.pays_of_bounds (s := (T : ℚ)) (f := (T : ℚ))
    (fun z hz => step z (Finset.mem_filter.mp hz).1)
    (fun z hz => step z (Finset.mem_filter.mp hz).1)
  linarith only [loss, inequality]

/-- The group working on the criterion need only show that a genuine
order-q element on a prime always leads to acceptance. Other failed predicates
cannot silently be excluded from the probability estimate. -/
def Packet (p q u : ℕ) (t : Tree) : Prop :=
  q.Prime ∧ p = q * u + 1 ∧ 8 * p.size ≤ q ∧
    (∀ z ∈ t.leaves, z.length = width p.size u) ∧
    (∀ z ∈ t.leaves, orderOf ((base z : ZMod p) ^ u) = q → t.accept z = true)

theorem packet_spec {p q u : ℕ} {t : Tree} (hp : p.Prime) (hb : 65 ≤ p.size)
    (packet : Packet p q u t) :
    (∀ z ∈ t.leaves, z.length ≤ p.size - 2) ∧
    2 * (p.size : ℚ) * (1 - t.mass) < 1 := by
  obtain ⟨hq, rep, big, len, pass⟩ := packet
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => hp.ne_one (by simpa [h] using rep))
  obtain ⟨_, hd, _⟩ := width_spec hp hb rep big
  have short (z) (hz : z ∈ t.leaves) := (len z hz).trans_le hd
  refine ⟨short, rare (failure_count hp hu (by omega) short ?_) ?_⟩
  · intro z hz
    obtain ⟨mem, reject⟩ := Finset.mem_filter.mp hz
    by_contra ne
    exact reject (pass z mem (order_projection hp hq rep
      (base_small (by omega : 2 ≤ p.size) (short z mem)).2 ne))
  · exact fun z hz => (len z (Finset.mem_filter.mp hz).1).ge

variable {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))

/-- Handle an arbitrary predicate on the prime inputs. This allows a
different method on all primes outside the packet domain. -/
theorem generate_subset {a : ℕ} (e2 : E2 (P.machine e) a) :
    ∃ m, ∀ p : ℕ, p.Prime → m ≤ p.size →
      (∀ z ∈ (P.tree p).leaves, z.length ≤ p.size - 2) →
      2 * (p.size : ℚ) * (1 - (P.tree p).mass) < 1 → (P.tree p).Pays p.size := by
  obtain ⟨j, he⟩ := primeTime_of_E2 (T := P.tree) (fun _ _ => ⟨rfl, rfl⟩) e2
  refine ⟨max j (245 + 2*a), fun p hp hs short fee =>
    pays_of_rare (a := a) (by omega) short ?_ fee⟩
  intro z hz
  apply he p hp (by omega) z
  have le : z.length ≤ p.size := (short z hz).trans (Nat.sub_le _ _)
  unfold budget
  nlinarith

theorem F_of_coverage (entry : e (active P.start) = 0) (valid : Valid P.tree)
    {a : ℕ} (e2 : E2 (P.machine e) a)
    (cover : EventuallyPrime fun p => ∃ q u, Packet p q u (P.tree p)) :
    EF.GeneratorJob (P.candidate e entry valid) := by
  obtain ⟨i, hi⟩ := generate_subset P e e2
  obtain ⟨j, hj⟩ := cover
  refine ⟨max 65 (max i j), fun b hb => (P.generator_iff e entry valid b).mpr ?_⟩
  intro p hp hs
  subst b
  obtain ⟨q,u,packet⟩ := hj p hp (by omega)
  obtain ⟨len, risk⟩ := packet_spec hp (by omega) packet
  exact hi p hp (by omega) len risk

end BitRace.OrderSample
