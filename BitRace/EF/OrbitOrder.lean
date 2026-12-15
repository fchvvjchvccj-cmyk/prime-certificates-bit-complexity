import Mathlib.Data.Nat.Totient
import BitRace.EF.SameFactor
import BitRace.EF.LocalShape

/-!
# A genuine local order from two authenticated readouts

The shape filter applies to one factor, not to the lcm across different
factors. The last theorem is a sufficient criterion for primality, not a
claim about coverage, production of the readings, or machine time.
-/

namespace BitRace.EF.OrbitOrder

theorem cast_one {p a : ℕ} (ha : 1 ≤ a) :
    (a : ZMod p) = 1 ↔ p ∣ a - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, Nat.cast_one, sub_eq_zero]

theorem order_at_prime {p x : ℕ} (hp : p.Prime) (hx : Nat.Coprime x p) :
    orderOf (x : ZMod p) ∣ p - 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime x hx
  have h : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, ← orderOf_units] at h
  exact h

theorem odd_block {t : ℕ} (ht : 0 < t) : ¬ 2 ∣ 2 ^ t - 1 := by
  have hd : 2 ∣ 2 ^ t := by
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl 0 ht)
    | succ t =>
      rw [Nat.pow_succ']
      exact Nat.dvd_mul_right _ _
  intro h
  have h1 := Nat.dvd_sub hd h
  rw [Nat.sub_sub_self (Nat.two_pow_pos t)] at h1
  exact Nat.ne_of_gt Nat.one_lt_two (Nat.eq_one_of_dvd_one h1)

theorem rough_block {t q : ℕ} (ht : t.Prime) (hgt : 2 < t) (hq : q.Prime)
    (hd : q ∣ 2 ^ t - 1) : 2 * t + 1 ≤ q := by
  have hq2 : q ≠ 2 := by
    intro he
    rw [he] at hd
    exact odd_block ht.pos hd
  have hc : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq.odd_of_ne_two hq2)
  have ho := order_at_prime hq hc
  let : Fact t.Prime := ⟨ht⟩
  have he : ((2 : ℕ) : ZMod q) ^ t = 1 := by
    rw [← Nat.cast_pow]
    exact (cast_one (Nat.two_pow_pos t)).mpr hd
  have hn : ((2 : ℕ) : ZMod q) ≠ 1 := by
    intro h
    have hq1 : q ∣ 1 := (cast_one (by decide : 1 ≤ (2 : ℕ))).mp h
    exact hq.ne_one (Nat.eq_one_of_dvd_one hq1)
  rw [orderOf_eq_prime he hn] at ho
  have htwo : 2 ∣ q - 1 := even_iff_two_dvd.mp (hq.even_sub_one hq2)
  have hcop := Nat.coprime_two_left.mpr (ht.odd_of_ne_two (Nat.ne_of_gt hgt))
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
    (hcop.mul_dvd_of_dvd_of_dvd htwo ho)
  exact Nat.le_trans (Nat.succ_le_succ hle)
    (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_lt hq.one_lt)))

/-- No local factorization or division by a symbolic gcd is needed:
the even order at each layer forces the next doubling. -/
theorem lift_even {G : Type*} [Monoid G] {x : G} {i f : ℕ}
    (h : orderOf (x ^ (2 ^ i)) = 2 * f) :
    orderOf x = 2 ^ (i + 1) * f := by
  induction i generalizing x with
  | zero =>
    rw [Nat.pow_zero, pow_one] at h
    exact h
  | succ i ih =>
    rw [Nat.pow_succ', pow_mul] at h
    have he := ih h
    have hd : 2 ∣ orderOf x := by
      apply Nat.dvd_trans _ (orderOf_pow_dvd 2)
      rw [he, pow_succ' (2 : ℕ) i, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    rw [orderOf_pow_of_dvd (by decide) hd] at he
    calc
      _ = 2 * (orderOf x / 2) := (Nat.mul_div_cancel' hd).symm
      _ = _ := by rw [he, pow_succ' (2 : ℕ) (i + 1), Nat.mul_assoc]

theorem signed_order {p i : ℕ} {x y : ZMod p} (hp : 1 < p) (hp2 : p ≠ 2)
    (hneg : x ^ (2 ^ i) = -y) (hodd : ¬ 2 ∣ orderOf y) :
    orderOf x = 2 ^ (i + 1) * orderOf y := by
  have ho : orderOf (-1 : ZMod p) = 2 := by
    apply orderOf_eq_prime
    · rw [sq, neg_mul_neg, one_mul]
    · intro h
      exact (ZMod.neg_one_eq_one_iff.mp h).elim (Nat.ne_of_gt hp) hp2
  have hc : Nat.Coprime (orderOf (-1 : ZMod p)) (orderOf y) := by
    rw [ho]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  apply lift_even
  rw [hneg, ← neg_one_mul y,
    (Commute.all (-1 : ZMod p) y).orderOf_mul_eq_mul_orderOf_of_coprime hc, ho]

/-- The rough block may be supplied independently. Its only local input is
the nontrivial return on this same p; both divisibilities concern that p. -/
theorem local_order {n x z y p i d H : ℕ} (hn : 1 < n) (hx : Nat.Coprime n x)
    (hp : p.Prime) (hpn : p ∣ n) (hfirst : x ^ (2 ^ i) % n = z)
    (hsum : y + z = n) (hy : 1 < y) (hd : 2 ^ (i + 1) * d ∣ n - 1)
    (hodd : ¬ 2 ∣ d) (hrough : ∀ q : ℕ, q.Prime → q ∣ d → H ≤ q)
    (hdrop : ¬ p ∣ y - 1) (hreturn : p ∣ y ^ d - 1) :
    orderOf (x : ZMod p) = 2 ^ (i + 1) * orderOf (y : ZMod p) ∧
    2 ^ (i + 1) * H ≤ orderOf (x : ZMod p) ∧
    orderOf (x : ZMod p) ∣ n - 1 ∧ orderOf (x : ZMod p) ∣ p - 1 := by
  have hp2 : p ≠ 2 := by
    have htwo : 2 ∣ n - 1 := by
      rw [pow_succ' (2 : ℕ) i, Nat.mul_assoc] at hd
      exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    intro h
    rw [h] at hpn
    have h1 := Nat.dvd_sub hpn htwo
    rw [Nat.sub_sub_self (Nat.le_of_lt hn)] at h1
    exact Nat.ne_of_gt Nat.one_lt_two (Nat.eq_one_of_dvd_one h1)
  have hneg : (x : ZMod p) ^ (2 ^ i) = -(y : ZMod p) := by
    have hc : (x : ZMod p) ^ (2 ^ i) = (z : ZMod p) := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', ← hfirst, Nat.mod_mod_of_dvd _ hpn]
    rw [hc, eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.add_comm z y, hsum,
      ZMod.natCast_eq_zero_iff]
    exact hpn
  have hfd : orderOf (y : ZMod p) ∣ d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← Nat.cast_pow]
    exact (cast_one (Nat.pow_pos (by omega : 0 < y))).mpr hreturn
  have hne : orderOf (y : ZMod p) ≠ 1 := by
    intro h
    exact hdrop ((cast_one (Nat.le_of_lt hy)).mp (orderOf_eq_one_iff.mp h))
  have hfpos : 0 < orderOf (y : ZMod p) := by
    apply Nat.pos_of_dvd_of_pos hfd
    by_cases hz : d = 0
    · rw [hz] at hodd
      exact False.elim (hodd (Nat.dvd_zero 2))
    · omega
  obtain ⟨q, hq, hqf⟩ := Nat.exists_prime_and_dvd hne
  have hf := Nat.le_trans (hrough q hq (Nat.dvd_trans hqf hfd)) (Nat.le_of_dvd hfpos hqf)
  have he := signed_order hp.one_lt hp2 hneg (fun e => hodd (Nat.dvd_trans e hfd))
  refine ⟨he, ?_, ?_, order_at_prime hp (hx.symm.of_dvd_right hpn)⟩
  · rw [he]
    exact Nat.mul_le_mul_left _ hf
  · rw [he]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hfd) hd

/-- Certified readings and a cleared small shape window suffice. In
particular the window may be nonempty; no threshold forcing p > √n is
required. Both exponents refer to x modulo the original n. -/
theorem prime_of_orbit {n x z y i t M : ℕ} (hn : 1 < n) (hx : Nat.Coprime n x)
    (hfirst : x ^ (2 ^ i) % n = z) (hsecond : x ^ (2 ^ (i + t)) % n = y)
    (ht : t.Prime) (hgt : 2 < t) (hd : 2 ^ (i + 1) * (2 ^ t - 1) ∣ n - 1)
    (hsum : y + z = n) (hy : 1 < y)
    (hb : n - 1 < (2 ^ (i + 1) * (2 * t + 1)) ^ 2 * (M + 1))
    (hc : LocalShape.Cleared n M) : n.Prime := by
  have hdn : 2 ^ t - 1 ∣ n - 1 := Nat.dvd_trans (Nat.dvd_mul_left _ _) hd
  obtain ⟨p, hp, hpn, hfac, _, hdrop, hreturn⟩ :=
    SameFactor.dyadic hn hx hfirst hsecond ht.pos hdn hsum hy
  have hp' : p.Prime := Nat.prime_def.mpr ⟨hp, hfac⟩
  obtain ⟨_, hlow, hN, hP⟩ := local_order hn hx hp' hpn hfirst hsum hy hd
    (odd_block ht.pos) (fun _ hq hqd => rough_block ht hgt hq hqd) hdrop hreturn
  obtain ⟨s, he⟩ := hpn
  by_cases h : s = 1
  · rw [he, h, Nat.mul_one]
    exact hp'
  have hs : 1 < s := by
    by_cases hz : s = 0
    · rw [hz, Nat.mul_zero] at he
      omega
    · omega
  have hb' := Nat.lt_of_lt_of_le hb
    (Nat.mul_le_mul_right (M + 1) (Nat.pow_le_pow_left hlow 2))
  exact False.elim (LocalShape.exclude he hp hs hN hP hb' hc)

end BitRace.EF.OrbitOrder
