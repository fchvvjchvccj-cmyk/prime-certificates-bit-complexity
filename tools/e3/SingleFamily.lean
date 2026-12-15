import tools.e3.SingleRows

/-! 把前驱的全部三因子放在同一无界族中。保留多少层可以在给定范围内另选。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip

def input (t : ℕ) := 4358144962*3^(8*t)+1

structure Period (t : ℕ) : Prop where
  big : 131072 ≤ t
  dvd : ∀ k : ℕ, 0 < k → k ≤ 65537 → k ∣ t

variable {t d m p : ℕ}

theorem unbounded (b : ℕ) : ∃ t, b ≤ t ∧ Period t := by
  suffices ∀ k : ℕ, ∃ t, b ≤ t ∧ 131072 ≤ t ∧ ∀ j, 0 < j → j ≤ k → j ∣ t by
    obtain ⟨t,h,a,c⟩ := this 65537
    exact ⟨t,h,a,c⟩
  intro k
  induction k with
  | zero => exact ⟨b+131072,by omega,by omega,fun _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨t,h,a,c⟩ := ih
    have := Nat.le_mul_of_pos_right t (Nat.succ_pos k)
    refine ⟨t*(k+1),h.trans this,a.trans this,fun j hj hk => ?_⟩
    by_cases e : j=k+1
    · rw [e];exact dvd_mul_left _ _
    exact (c j hj (by omega)).trans (dvd_mul_right _ _)

theorem Period.pow (h : Period t) (hm : 0 < m) (hb : m ≤ 65537)
    (hc : Nat.Coprime 3 m) (k : ℕ) : 3^(k*t) ≡ 1 [MOD m] := by
  obtain ⟨s,e⟩ := (h.dvd m.totient (Nat.totient_pos.mpr hm) ((Nat.totient_le _).trans hb)).trans
    (dvd_mul_left t k)
  rw [e,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow s

theorem Period.res (h : Period t) (hm : 0 < m) (hb : m ≤ 65537)
    (hc : Nat.Coprime 3 m) : input t ≡ 4358144963 [MOD m] := by
  exact ((h.pow hm hb hc 8).mul_left 4358144962).add_right 1

theorem Period.dv (h : Period t) : 65537 ∣ input t :=
  ((h.res (m:=65537) (by decide) le_rfl (by decide)).dvd_iff dvd_rfl).mpr (by decide)

theorem Period.eight (h : Period t) : input t%8 = 3 :=
  h.res (m:=8) (by decide) (by decide) (by decide)

theorem Period.coprime (h : Period t) (hm : 0 < m) (hb : m < 65537) :
    m.Coprime (input t) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hv
  have small := (Nat.le_of_dvd hm hd).trans_lt hb
  by_cases e : p = 3
  · subst p
    have := h.big
    have dv : 3 ∣ 4358144962*3^(8*t) :=
      (dvd_pow_self 3 (by omega : 8*t ≠ 0)).trans (dvd_mul_left _ _)
    exact (by decide : ¬ 3 ∣ 1) ((Nat.dvd_add_right dv).mp hv)
  have hc : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun d =>
    e ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have dv : p ∣ 65537*66499 := ((h.res hp.pos small.le hc).dvd_iff dvd_rfl).mp hv
  rcases hp.dvd_mul.mp dv with a|a
  · exact small.ne ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp a)
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp a
    omega

theorem Period.large (_h : Period t) : t < (input t).size := by
  apply Nat.lt_size.mpr
  have := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : t ≤ 8*t))
  unfold input
  omega

theorem Period.composite (h : Period t) : ¬ (input t).Prime := by
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 65537) hp).mp h.dv
  have ht := h.big
  have := Nat.lt_size.mp (show 17 < (input t).size from lt_trans (by omega) h.large)
  omega

private theorem twelve (hd : 12 ∣ d) (he : 3^12 ≡ 1 [MOD m]) : 3^d ≡ 1 [MOD m] := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using he.pow k

theorem Period.shape (h : Period t) (hd : 12 ∣ d) (hl : d ≤ 2*t) :
    Shape (3^(8*t-d)) (2179072481*3^d) (input t) := by
  have ht := h.big
  have df : 12 ∣ 8*t-d := Nat.dvd_sub ((h.dvd 12 (by decide) (by decide)).trans
    (dvd_mul_left _ _)) hd
  have pos : 0 < 3^d := by positivity
  constructor
  · omega
  · have hi : 2179072486 ≤ 3^(8*t-d-d) := le_trans (by decide : 2179072486 ≤ 3^20)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hh := Nat.mul_le_mul_left (3^d) hi
    rw [← pow_add,show d+(8*t-d-d) = 8*t-d by omega] at hh
    omega
  · unfold input
    conv_lhs => rw [show 8*t = (8*t-d)+d by omega,pow_add]
    ring
  · exact (twelve hd (m:=4) (by decide)).mul_left 2179072481
  · exact (ZMod.natCast_eq_natCast_iff ..).mpr (twelve df (m:=5) (by decide)) |>.trans (by simp)
  · exact (ZMod.natCast_eq_natCast_iff ..).mpr ((twelve hd (m:=5) (by decide)).mul_left 2179072481)
      |>.trans (by decide)
  · exact (ZMod.natCast_eq_natCast_iff ..).mpr (twelve df (m:=7) (by decide)) |>.trans (by simp)
  · exact (ZMod.natCast_eq_natCast_iff ..).mpr ((twelve hd (m:=7) (by decide)).mul_left 2179072481)
      |>.trans (by decide)

end BitRace.Replay.Composite.SingleLate
