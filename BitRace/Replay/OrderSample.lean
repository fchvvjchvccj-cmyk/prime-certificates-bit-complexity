import BitRace.Handoff

/-! One-word sampling for a prime-order packet. The arithmetic coverage
condition says every nontrivial projection is accepted on a prime.
It is not a claim that the requisite packet or fast machine always exists. -/
namespace BitRace.OrderSample

open StackSaving Replay

/-- Low bits are the random word. A leading high 1 avoids zero, duplicate
encodings and reduction modulo the input. -/
def base (z : Bits) : ℕ := prepend z 1

theorem base_bits (z : Bits) : (base z).bits = z ++ [true] := by
  rw [base, prepend_bits z Nat.one_pos, Nat.one_bits]

theorem base_inj : Function.Injective base := by
  intro z w eq
  exact List.append_cancel_right (show z ++ [true] = w ++ [true] by rw [← base_bits, ← base_bits, eq])

theorem base_small {p : ℕ} (hb : 2 ≤ p.size) {z : Bits} (h : z.length ≤ p.size - 2) :
    0 < base z ∧ base z < p := by
  have len : (base z).size = z.length + 1 := by
    rw [← Nat.size_eq_bits_len, base_bits]
    simp
  exact ⟨prepend_pos _ Nat.one_pos, (Nat.size_le.mp (show (base z).size ≤ p.size - 1 by omega)).trans_le
    (Nat.lt_size.mp (by omega))⟩

/-- For large q this is at most b−2 bits and costs no rejection sampling.
The sampler selects from [2^d,2^(d+1)) using d fair bits. -/
def width (b u : ℕ) := (2 * b * u).size

theorem width_spec {p q u : ℕ} (hp : p.Prime) (hb : 65 ≤ p.size)
    (rep : p = q * u + 1) (big : 8 * p.size ≤ q) :
    0 < width p.size u ∧ width p.size u ≤ p.size - 2 ∧
      2 * p.size * u < 2 ^ width p.size u := by
  have h₁ := Nat.mul_le_mul_right u big
  have h₂ := Nat.lt_size_self p
  rw [show p.size = p.size - 2 + 2 by omega, pow_add] at h₂
  have hu : 0 < u := Nat.pos_of_ne_zero (by
    intro zero
    rw [zero, mul_zero, zero_add] at rep
    exact hp.ne_one rep)
  refine ⟨Nat.size_pos.mpr (by positivity), Nat.size_le.mpr ?_, Nat.lt_size_self _⟩
  change p < 2 ^ (p.size - 2) * 4 at h₂
  nlinarith only [rep, h₁, h₂]

/-- A certificate can establish the order condition using the projection
a^u on prime inputs. No statement about composite inputs is used here. -/
theorem order_projection {p q u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (rep : p = q * u + 1) {z : Bits} (hz : base z < p)
    (good : (base z : ZMod p) ^ u ≠ 1) : orderOf ((base z : ZMod p) ^ u) = q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have nonzero : (base z : ZMod p) ≠ 0 := by
    intro eq
    have h := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt hz, ZMod.val_zero] at h
    exact (prepend_pos z Nat.one_pos).ne' h
  apply orderOf_eq_prime _ good
  rw [← pow_mul, mul_comm u, show q*u = p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one nonzero

/-- A degree-u polynomial has no more than u roots. It is enough to
know that each failed word maps injectively to one of them. -/
theorem failure_count {t : Tree} {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (hb : 2 ≤ p.size)
    (short : ∀ z ∈ t.leaves, z.length ≤ p.size - 2)
    (failure : ∀ z ∈ t.bad, (base z : ZMod p) ^ u = 1) :
    t.bad.card ≤ u := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ↥t.bad → ZMod p := fun z => base z.val
  have inj : Function.Injective f := by
    intro i j eq
    have h := congrArg ZMod.val eq
    unfold f at h
    have lo (z : ↥t.bad) := (base_small hb (short z.val (Finset.mem_filter.mp z.property).1)).2
    rw [ZMod.val_natCast_of_lt (lo i), ZMod.val_natCast_of_lt (lo j)] at h
    exact Subtype.ext (base_inj h)
  by_contra! lt
  have eq : (Polynomial.X ^ u : Polynomial (ZMod p)) = 1 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro z
      simpa [f] using failure z.val z.property
    · simp [lt]
  have deg := congrArg Polynomial.natDegree eq
  simp at deg
  omega

/-- A cap on bad leaf count and a lower bound on the length of each
bad word suffice. The good leaves may have varying lengths. -/
theorem rare {b u : ℕ} {t : Tree} (count : t.bad.card ≤ u)
    (deep : ∀ z ∈ t.bad, width b u ≤ z.length) :
    (2 * (b : ℚ)) * (1 - t.mass) < 1 := by
  have bound : 1 - t.mass ≤ (u : ℚ) / 2 ^ width b u := by
    rw [← t.bad_mass]
    calc
      _ ≤ t.bad.sum (fun _ => (1 : ℚ) / 2 ^ width b u) := by
        apply Finset.sum_le_sum
        intro z hz
        unfold weight
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (deep z hz))
      _ = (t.bad.card : ℚ) / 2 ^ width b u := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℚ) ≤ 2*b))
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
  exact_mod_cast (show 2 * b * u < 2 ^ width b u from Nat.lt_size_self _)

end BitRace.OrderSample
