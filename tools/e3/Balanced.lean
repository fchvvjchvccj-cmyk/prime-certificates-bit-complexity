import tools.e3.DensePrime

/-! 两个素因子同位长、远离平方且均大于所有标记字的半素数族。 -/
namespace BitRace.Replay.Composite.Semiprime

open LiveReuse Finset Classical
noncomputable section

variable {m t p q : ℕ}

theorem Balanced.lt (h : Balanced t p q) : q < p := by
  have := h.gap
  have ht : 0 < (2:ℕ)^(9*t) := by positivity
  omega

theorem Balanced.range (h : Balanced t p q) :
    2^(18*t) < p*q ∧ 18*t < (p*q).size ∧ (p*q).size ≤ 20*t+1 := by
  have hi := Nat.mul_le_mul h.upper (h.lt.le.trans h.upper)
  have hl := Nat.mul_lt_mul_of_pos_left h.lower h.larger.pos
  have hlo := Nat.mul_lt_mul_of_pos_right (h.lower.trans h.lt)
    (show 0 < 2^(9*t) by positivity)
  have low := hlo.trans hl
  rw [← pow_add,show 9*t+9*t=18*t by omega] at low
  rw [← pow_add,show 10*t+10*t=20*t by omega] at hi
  exact ⟨low,Nat.lt_size.mpr low.le,Nat.size_le.mpr
    (hi.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))⟩

theorem Balanced.mod12 (h : Balanced t p q) : p*q%12 = 1 := by
  have hs := h.start
  have low := h.lower
  have ha : 4 ≤ 2^(9*t) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 9*t)
  have h₂ : ¬ 2 ∣ q := fun hd => by
    have := (Nat.dvd_prime h.smaller).mp hd
    omega
  have h₃ : ¬ 3 ∣ q := fun hd => by
    have := (Nat.dvd_prime h.smaller).mp hd
    omega
  rw [Nat.mul_mod,h.residue]
  have hr : q%12 = 1 ∨ q%12 = 5 ∨ q%12 = 7 ∨ q%12 = 11 := by omega
  rcases hr with a|a|a|a <;> rw [a]

theorem Balanced.side (h : Balanced t p q) (hm : 131072 ≤ m) (ht : m ≤ t) :
    Side m (p*q) p q := by
  have := h.range.2.1
  have := h.mod12
  exact ⟨hm,by omega,Nat.odd_iff.mpr (by omega),rfl,h.larger,h.smaller.one_lt,h.lt.le⟩

theorem Balanced.unit (h : Balanced t p q) (hm : 131072 ≤ m) (ht : m ≤ t)
    {z : Bits} (hz : z ∈ words (p*q)) :
    (Marked.base z).Coprime (p*q) ∧ (value (p*q) z).Coprime (p*q) := by
  have hs := h.side hm ht
  have hb := h.range.2.2
  have hw : WordScan.width (p*q).size+4 ≤ 9*t := by unfold WordScan.width; omega
  have hu := (Marked.interval z).2
  rw [mem_words.mp hz] at hu
  have hx := hu.trans_le ((Nat.pow_le_pow_right (by decide) hw).trans h.lower.le)
  have hp := (Frame.raw_base (by have := hs.big; omega : 2048 ≤ (p*q).size)
    (mem_words.mp hz)).1
  have hc : (Marked.base z).Coprime (p*q) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨(h.larger.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp (hx.trans h.lt))).symm,
      (h.smaller.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hx)).symm⟩
  have hr : (radix (p*q)).Coprime (p*q) := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr hs.odd
  have hv : Marked.base z ≡ value (p*q) z * radix (p*q) [MOD p*q] :=
    Marked.MontGuard.represented hs.odd.pos hr
  have ha : (value (p*q) z * radix (p*q)).Coprime (p*q) :=
    hv.gcd_eq.symm.trans hc.gcd_eq_one
  exact ⟨hc,(Nat.coprime_mul_iff_left.mp ha).1⟩

theorem Balanced.rate (h : Balanced t p q) (hm : 131072 ≤ m) (ht : m ≤ t) :
    2^(t/2) * (skipped m (p*q)).card < count (p*q) := by
  have hs := (h.side hm ht).absolute
  have sub : skipped m (p*q) ⊆ escaped m (p*q) := by
    intro z hz
    obtain ⟨hw,hn⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hw,fun hb => hn ⟨hb,h.unit hm ht hw⟩⟩
  have hc := card_le_card sub
  have hg := h.common
  have hl : 16 ≤ (2:ℕ)^(6*t) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 4 ≤ 6*t)
  have hm' : (skipped m (p*q)).card < 2^(6*t+1) := by rw [pow_succ]; omega
  have he := Nat.mul_lt_mul_of_pos_left hm' (by positivity : 0 < 2^(t/2))
  rw [← pow_add] at he
  have hb := h.range.2.1
  exact he.trans_le (Nat.pow_le_pow_right (by decide) (by unfold WordScan.width; omega))

/-- 以二、三幂作已知部分的前驱充分窗口仍很大。这里不假定会逐项走到末尾。 -/
theorem Balanced.window (h : Balanced t p q) {i j u H : ℕ}
    (he : p*q = (2^i*3^j)*u+1) (hc : u < ((2^i*3^j)*H)^2) :
    2^(4*t) < H := by
  have hv : p*q-1 = 2^i*3^j*u := by omega
  have hp : 1 ≤ p*q := Nat.mul_pos h.larger.pos h.smaller.pos
  have lt₂ : i < t := by
    by_contra! hi
    apply h.two
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hp,hv]
    exact (pow_dvd_pow 2 hi).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have lt₃ : j < t := by
    by_contra! hj
    apply h.three
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hp,hv]
    exact (pow_dvd_pow 3 hj).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hf : 2^i*3^j ≤ 2^(3*t) := by
    rw [show 3*t = t+2*t by omega,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lt₂.le)
      ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j).trans
        (Nat.pow_le_pow_right (by decide) lt₃.le))
  by_contra! hh
  have hw := Nat.mul_le_mul hf (hc.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hf hh) 2))
  rw [← pow_add,← pow_mul,← pow_add] at hw
  have high := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 3*t+(3*t+4*t)*2 < 18*t by have := h.start; omega)
  have := h.range.1
  omega

theorem balanced_family (m b W : ℕ) (hm : 131072 ≤ m) (hw : 0 < W) :
    ∃ t p q, Balanced t p q ∧ b < (p*q).size ∧ (p*q).Coprime W ∧
      2^(t/2)*(skipped m (p*q)).card < count (p*q) ∧
      (∀ z ∈ words (p*q), (Marked.base z).Coprime (p*q) ∧ (value (p*q) z).Coprime (p*q)) ∧
      ∀ z ∈ slowWords m (p*q), ∀ auth l,
        ShortOrder.Prefix.Reuse.test auth (p*q) (value (p*q) z) (2::l) =
          ⟨false,[(p*q-1)/2],[],none⟩ ∧
        LiftReuse.test auth (p*q) (value (p*q) z) l =
          ⟨false,[(p*q-1)/6],[],none⟩ := by
  let t := m+b+W
  have ht : m ≤ t := by unfold t; omega
  obtain ⟨p,q,h⟩ := balanced (by omega : 32 ≤ t)
  have hv : W < q := by
    have := Nat.lt_two_pow_self (n := 9*t)
    have := h.lower
    unfold t at *
    omega
  have hc := Nat.coprime_mul_iff_left.mpr
    ⟨h.larger.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw (hv.trans h.lt)),
      h.smaller.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw hv)⟩
  have := h.range.2.1
  refine ⟨t,p,q,h,by unfold t at *; omega,hc,h.rate hm ht,fun _ hz => h.unit hm ht hz,?_⟩
  intro z hz
  have := h.mod12
  exact Late.calls (mem_filter.mp hz).2 hm (by omega)

end
end BitRace.Replay.Composite.Semiprime
