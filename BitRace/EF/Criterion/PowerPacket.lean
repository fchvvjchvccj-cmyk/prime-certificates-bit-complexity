import BitRace.EF.Criterion.Order

/-! 素数幂阶的无 gcd 判据。k = 2 时完全没有多项式检查。 -/

namespace BitRace.EF.Criterion

open Window

variable {n p q F u y d k z r a : ℕ}

/-- 排除包直接排除每个符合余类条件的小除数，无须假设除数为素数。 -/
theorem excludes (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z) (hn : n < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ F) (hu : n = F * u + 1)
    {packet : Packet k z} (hc : Checked n F u packet)
    (hd : 1 < d) (hv : d ∣ n) (hs : d ^ 2 ≤ n) (h : F ∣ d - 1) : False := by
  obtain ⟨x, hx⟩ := h
  have he : d = F * x + 1 := by omega
  have hx' : 0 < x := by by_contra! h₀; rw [show x = 0 by omega, mul_zero] at he; omega
  obtain ⟨i, hi, hl, hr⟩ := locate hk hz hn hf hx' he hs
  let piece := packet ⟨i,hi⟩
  have hc' : piece.valid n F u := hc ⟨i, hi⟩
  have hroot := band_root hk hz hf hu he hc'.2.1 hv hl hr
  have hdg := (Polynomial.natDegree_sub_le (form piece.pos) (form piece.neg)).trans
    (max_le (degree_form _) (degree_form _))
  have ht := chart_sound hdg hc'.2.2 hl (Nat.le_sub_one_of_lt hr) hroot
  rcases ht with ht | ht
  · nlinarith
  · exact ht (he ▸ hv)

theorem power_sound (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z) (hn : n < (2 ^ z) ^ (4 * k))
    (hf : (2 ^ z) ^ (k + 2) ≤ q ^ (r + 1)) (hu : n = q ^ (r + 1) * u + 1)
    (hq : q.Prime) (he : PowerWitness n q r y)
    {packet : Packet k z} (hc : Checked n (q ^ (r + 1)) u packet) : n.Prime := by
  obtain ⟨d, hd, hv, ho⟩ := visible_order hq hu he
  have hn' : 2 ≤ n := hd.two_le.trans (Nat.le_of_dvd (by omega) hv)
  by_contra h
  obtain ⟨a, ha, hav, hs, hf'⟩ := small_divisor hn' h hu hd hv ho
  exact excludes hk hz hn hf hu hc ha hav hs hf'

/-- 素数幂阶大于平方根时，不生成任何排除包，也不检验 gcd。 -/
theorem no_packet (hq : q.Prime) (hu : n = q ^ (r + 1) * u + 1)
    (hf : n < (q ^ (r + 1) + 1) ^ 2) (he : PowerWitness n q r y) : n.Prime := by
  obtain ⟨d, hd, hv, ho⟩ := visible_order hq hu he
  have hn : 2 ≤ n := hd.two_le.trans (Nat.le_of_dvd (by omega) hv)
  by_contra h
  obtain ⟨a, ha, _, hs, hf'⟩ := small_divisor hn h hu hd hv ho
  have h₁ := Nat.le_of_dvd (show 0 < a - 1 by omega) hf'
  exact hf.not_ge ((Nat.pow_le_pow_left (by omega : q ^ (r + 1) + 1 ≤ a) 2).trans hs)

/-- q 为素数时的具体入口。只需非平凡 y 和一次 q 次幂核查。 -/
theorem k_two (hq : q.Prime) (hu : n = q * u + 1)
    (hn : n < (2 ^ z) ^ 8) (hf : (2 ^ z) ^ 4 ≤ q)
    (hy : 1 < y) (hyn : y < n) (he : y ^ q ≡ 1 [MOD n]) : n.Prime := by
  have hsq : n < (q + 1) ^ 2 := by
    apply hn.trans_le
    rw [show 8 = 4 * 2 by decide, pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  apply no_packet (r := 0) (y := y) hq (by simpa using hu) (by simpa using hsq)
  refine ⟨by omega, hyn, by simpa using he, ?_⟩
  rw [pow_zero, pow_one]
  exact fun h => hy.ne' (h.eq_of_lt_of_lt hyn (by omega))

/-- 原来的确切阶见证在素数幂情形自动提供更便宜的检查条件。 -/
theorem power_of_exact (hq : q.Prime) (hn : 1 < n)
    (he : ExactOrder n (q ^ (r + 1)) y) : PowerWitness n q r y := by
  refine ⟨he.1, he.2.1, he.2.2.1, ?_⟩
  have hd : q ∣ q ^ (r + 1) := by rw [pow_succ']; exact dvd_mul_right _ _
  have hc := he.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hd, by have := hq.pos; positivity⟩)
  rw [pow_succ, Nat.mul_div_cancel _ hq.pos] at hc
  intro h
  exact hn.ne' (hc.eq_one_of_dvd ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ he.1)).mp h.symm))

theorem prime_iff_power_packet (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hn : n < (2 ^ z) ^ (4 * k)) (hf : (2 ^ z) ^ (k + 2) ≤ q ^ (r + 1))
    (hu : n = q ^ (r + 1) * u + 1) (hq : q.Prime) :
    n.Prime ↔ ∃ y, PowerWitness n q r y ∧ ∃ packet : Packet k z, Checked n (q ^ (r + 1)) u packet := by
  constructor
  · intro hp
    obtain ⟨y, he, hc⟩ := (prime_iff_packet hk hz hn hf hu hp.two_le).mp hp
    exact ⟨y, power_of_exact hq hp.one_lt he, hc⟩
  · rintro ⟨y, he, p, hc⟩
    exact power_sound hk hz hn hf hu hq he hc

end BitRace.EF.Criterion
