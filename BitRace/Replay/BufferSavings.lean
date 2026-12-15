import BitRace.Replay.BufferPair
import BitRace.Replay.Retry

namespace BitRace.Replay.Deferred

def refund (d : ℕ) (t : Tree) :=
  t.bad.sum fun z => weight z * ((min d z.length : ℕ) : ℚ)

theorem refund_nonneg (d : ℕ) (t : Tree) : 0 ≤ refund d t :=
  Finset.sum_nonneg fun z _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _)

theorem refund_mono {d d' : ℕ} (h : d ≤ d') (t : Tree) : refund d t ≤ refund d' t := by
  exact Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_min h le_rfl)) (EF.weight_pos z).le

/-- The size cap d is fixed for the whole program. This stronger formula
applies on any individual tree whose failed leaves all have length at least d. -/
theorem refund_eq (d : ℕ) (t : Tree) (deep : ∀ z ∈ t.bad, d ≤ z.length) :
    refund d t = (1 - t.mass) * (d : ℚ) := by
  rw [← t.bad_mass, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun z hz => by rw [min_eq_left (deep z hz)])

variable {S : Type} {d k h : ℕ} (P : Plan S)
  (g : Label S d ≃ Fin (k+1)) (v : Addr S ≃ Fin (h+1))

theorem failure_identity (n : ℕ) :
    failureWork (pair P g v) n + refund d (P.tree n) = failureWork (P.machine v) n := by
  let t := P.tree n
  change (t.bad.sum fun z => weight z * (cost d t z : ℚ)) + refund d t =
    (t.bad.sum fun z => weight z * (t.cost z : ℚ))
  rw [refund, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have neg := (Finset.mem_filter.mp hz).2
  have eq := cost_identity d t z
  rw [saved, ite_eq_right neg] at eq
  rw [← mul_add, ← Nat.cast_add, eq]

theorem work_identity (n : ℕ) :
    ((pair P g v).Z n).sum (fun z => weight z * ((pair P g v).g n z : ℚ)) +
      refund d (P.tree n) =
    ((P.machine v).Z n).sum (fun z => weight z * ((P.machine v).g n z : ℚ)) := by
  rw [← cost_split, ← cost_split, success_unchanged, add_assoc, failure_identity]

/-- Full gain per successful certificate, already accounting for retries. -/
theorem expected_identity (n : ℕ) :
    (pair P g v).G n + refund d (P.tree n) / (P.tree n).mass = (P.machine v).G n := by
  unfold Machines.G
  change _ / (P.tree n).mass + _ = _ / (P.tree n).mass
  rw [← add_div, work_identity]

theorem mass_pos (valid : Valid P.tree) {p : ℕ} (hp : p.Prime) :
    0 < (P.tree p).mass := by
  obtain ⟨z, hz⟩ := valid.complete p hp
  exact Finset.sum_pos (fun w _ => EF.weight_pos w)
    ⟨z, Finset.mem_filter.mpr ⟨Tree.accepted_leaf hz, hz⟩⟩

theorem never_slower (n : ℕ) : (pair P g v).G n ≤ (P.machine v).G n := by
  rw [← expected_identity P g v n]
  have rate : 0 ≤ (P.tree n).mass := Finset.sum_nonneg (fun z _ => (EF.weight_pos z).le)
  exact le_add_of_nonneg_right (div_nonneg (refund_nonneg _ _) rate)

/-- The empty word cannot be a leaf on a prime: by prefix-freeness it
would be the only leaf, and a successful empty certificate is forbidden. -/
theorem refund_one (valid : Valid P.tree) {p : ℕ} (hp : p.Prime) :
    refund 1 (P.tree p) = 1 - (P.tree p).mass := by
  have deep (z : Bits) (hz : z ∈ (P.tree p).bad) : 1 ≤ z.length := by
    by_contra! h
    have he : z = [] := List.length_eq_zero_iff.mp (by omega)
    subst z
    obtain ⟨w, hw⟩ := valid.complete p hp
    have pos := (valid.sound p w hw).2.1
    have eq := (P.tree p).prefix_free (Finset.mem_filter.mp hz).1
      (Tree.accepted_leaf hw) (show [] <+: w from ⟨w, rfl⟩)
    rw [← eq] at pos
    contradiction
  simpa using refund_eq 1 (P.tree p) deep

theorem one_bit_gain (g₁ : Label S 1 ≃ Fin (k+1)) (valid : Valid P.tree)
    {p : ℕ} (hp : p.Prime) :
    (pair P g₁ v).G p + (1 - (P.tree p).mass) / (P.tree p).mass = (P.machine v).G p := by
  rw [← refund_one P valid hp]
  exact expected_identity P g₁ v p

/-- A single bit makes equality strictly winning whenever the input has
a failing leaf. A bound on the original G alone is insufficient at mass one. -/
theorem weak_to_strict (g₁ : Label S 1 ≃ Fin (k+1)) (valid : Valid P.tree)
    {p : ℕ} (hp : p.Prime) {u : ℚ} (weak : (P.machine v).G p ≤ u)
    (tie : (P.machine v).G p = u → (P.tree p).mass < 1) :
    (pair P g₁ v).G p < u := by
  rcases weak.eq_or_lt with eq | lt
  · have savedTime := div_pos (sub_pos.mpr (tie eq)) (mass_pos P valid hp)
    linarith only [one_bit_gain P v g₁ valid hp, savedTime, eq]
  · exact lt_of_le_of_lt (never_slower P g₁ v p) lt

end BitRace.Replay.Deferred
