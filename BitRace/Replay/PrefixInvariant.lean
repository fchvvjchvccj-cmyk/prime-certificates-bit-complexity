import BitRace.SquareOrder

/-! A prefix test with a delayed powering check. An unverified composite
can only be dropped, never retained. Enough retained factors can force
primality without finding the exact order or handling the remaining list. -/
namespace BitRace.ShortOrder.Prefix
open EF.Criterion EF.Criterion.LargeOrder

variable {n a e f c q k : ℕ} {seen : Bool}

/-- Compare bit lengths instead of forming a square or a discriminant. -/
def Long (n f : ℕ) := (n.size+1)/2 < f.size
instance (n f : ℕ) : Decidable (Long n f) := by unfold Long; infer_instance

theorem long_enough (h : Long n f) : n < f^2 := by
  have lo : 2^((n.size+1)/2) ≤ f := Nat.lt_size.mp h
  refine (Nat.lt_size_self _).trans_le (le_trans ?_ (Nat.pow_le_pow_left lo 2))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The retained product forces all small prime factors to be 1 mod f.
The projection a^k appears only in this proof. -/
theorem force_retained (ha : 0 < a) (hf : 0 < f)
    (t : Tracks n a (f*k) f c) (g : n.Coprime c) : Window.Forced n f := by
  intro d hd hv _
  have : Fact d.Prime := ⟨hd⟩
  let x := (a : ZMod d)^k
  have unit : x^f = 1 := by
    rw [show x = (a : ZMod d)^k from rfl, ← pow_mul, mul_comm]
    exact power_one_iff.mpr (t.unit.of_dvd hv)
  have nonzero : x ≠ 0 := by
    intro eq
    rw [eq, zero_pow hf.ne'] at unit
    exact zero_ne_one unit
  have ord : orderOf x = f := by
    apply orderOf_eq_of_pow_and_pow_div_prime unit
    intro q hq dvd eq
    have gc := (t.forces g q hq dvd).of_dvd_left hv
    apply hd.coprime_iff_not_dvd.mp gc
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp
    symm
    apply power_one_iff.mp
    rw [mul_comm f, Nat.mul_div_assoc k dvd, pow_mul]
    exact eq
  rw [← ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)

theorem retained_sound (hn : 1 < n) (ha : 0 < a) (big : Long n f)
    (t : Tracks n a (f*k) f c) (g : n.Coprime c) : n.Prime := by
  have sq := long_enough big
  have hf : 0 < f := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at sq
  by_contra bad
  have pd := Nat.minFac_prime (show n ≠ 1 by omega)
  have lo := Nat.minFac_sq_le_self (show 0 < n by omega) bad
  have dv := force_retained ha hf t g _ pd (Nat.minFac_dvd n) lo
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt pd.one_lt) dv
  exact sq.not_ge ((Nat.pow_le_pow_left (by omega : f ≤ n.minFac) 2).trans lo)

/-- If seen is set the current exponent is known to work. Otherwise the
correctness invariant is conditional on a power test that can be delayed. -/
structure Pending (n a e f c : ℕ) (seen : Bool) : Prop where
  valid : seen = true → a^e ≡ 1 [MOD n]
  track : a^e ≡ 1 [MOD n] → Tracks n a e f c

theorem start (n a e : ℕ) : Pending n a e 1 1 false :=
  ⟨by simp, fun h => ⟨h,fun _ => Nat.coprime_one_right _,
    fun _ _ hd dv => (hd.ne_one (Nat.dvd_one.mp dv)).elim⟩⟩

theorem on_drop (dv : f ∣ e) (old : Pending n a (e*q) f c seen)
    (yes : a ^ e ≡ 1 [MOD n]) : Pending n a e f c true := by
  have u := yes.pow q
  rw [← pow_mul, one_pow] at u
  exact ⟨fun _ => yes, fun _ => LargeOrder.drop (old.track u) dv yes⟩

theorem on_keep (hn : 1 < n) (ha : 0 < a) (hq : q.Prime)
    (old : Pending n a (e*q) f c seen) (no : ¬ a ^ e ≡ 1 [MOD n]) :
    Pending n a (e*q) (f*q) (accumulate n c (a^e % n)) seen :=
  ⟨old.valid, fun u => LargeOrder.keep hn ha hq (old.track u) no⟩

end BitRace.ShortOrder.Prefix
