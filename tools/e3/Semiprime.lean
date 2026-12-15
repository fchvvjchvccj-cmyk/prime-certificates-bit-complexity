import tools.e3.LiftReuse

/-! 用两个不同大素数的乘积，同时控制低阶前筛与总幂同余。 -/
namespace BitRace.Replay.Composite.Semiprime

open LiveReuse BitRace.Marked.MontGuard

variable {m n p q : ℕ}

def count (n : ℕ) := 2^WordScan.width n.size

structure Pair (m n p q : ℕ) : Prop where
  start : 131072 ≤ m
  big : m ≤ n.size
  eq : n = p*q
  large : p.Prime
  small : q.Prime
  sep : q < p
  lo : 8190 < q
  fit : q ≤ count n
  residue : n%72 = 13
  exponent : n ≡ 13 [MOD q-1]

theorem family (m b wheel t : ℕ) (hm : 131072 ≤ m) (hw : 0 < wheel) :
    ∃ n p q, b < n.size ∧ n.Coprime wheel ∧ t < q ∧ Pair m n p q := by
  obtain ⟨q,hq,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (wheel+t+8190)
    (by decide : (936:ℕ) ≠ 0) (by decide : Nat.Coprime 73 936)
  have hq72 : q ≡ 1 [MOD 72] := (hmod.of_dvd (by decide : 72 ∣ 936)).trans (by decide)
  have hq13 := hmod.of_dvd (by decide : 13 ∣ 936)
  have hc : Nat.Coprime 13 (q-1) := by
    rw [Nat.ModEq] at hq13
    exact (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨p,hp,hpr,hres⟩ := Nat.forall_exists_prime_gt_and_modEq (2^(m+b+4*q.size))
    (by omega : q-1 ≠ 0) hc
  have hlt : q < p := (Nat.lt_size_self q).trans_le
    ((Nat.pow_le_pow_right (by decide) (show q.size ≤ m+b+4*q.size by omega)).trans hp.le)
  have hs := Nat.lt_size.mpr (hp.le.trans (Nat.le_mul_of_pos_right p hprime.pos))
  have hdiv : 72 ∣ q-1 := by rw [Nat.ModEq] at hq72; omega
  have hq1 : q ≡ 1 [MOD q-1] := Nat.ModEq.symm
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr (dvd_refl _))
  have he : p*q ≡ 13 [MOD q-1] := by simpa using hres.mul hq1
  refine ⟨p*q,p,q,by omega,?_,by omega,hm,by omega,rfl,hpr,hprime,hlt,by omega,?_,?_,he⟩
  · exact Nat.coprime_mul_iff_left.mpr
      ⟨hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw (by omega)),
       hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw (by omega))⟩
  · apply (Nat.lt_size_self q).le.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold WordScan.width
    omega
  · exact he.of_dvd hdiv

theorem Pair.odd (h : Pair m n p q) : Odd n := by
  have := h.residue
  rw [Nat.odd_iff]
  omega

theorem Pair.composite (h : Pair m n p q) : ¬ n.Prime := by
  rw [h.eq]
  exact Nat.not_prime_mul h.large.ne_one h.small.ne_one

theorem Pair.reduce (h : Pair m n p q) {a : ℕ} (hc : a.Coprime q) :
    a^(n-1) ≡ a^12 [MOD q] := by
  have he := h.exponent
  have hq := h.lo
  have hn := h.residue
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : 13 ≤ n)).mp he.symm
  rw [show n-1 = (q-1)*k+12 by omega,pow_add,pow_mul]
  simpa using ((Nat.ModEq.pow_card_sub_one_eq_one h.small hc).pow k).mul_right (a^12)

theorem Pair.raw_lt (h : Pair m n p q) {z : Bits} (hz : z.length = WordScan.width n.size) :
    Marked.base z < p := by
  have hb := h.big
  have hm := h.start
  have hf := Marked.square_fits (by omega : 2048 ≤ n.size)
  have hx := (Marked.interval z).2
  rw [hz] at hx
  by_contra! le
  have := Nat.pow_lt_pow_left (le.trans_lt hx) (by decide : (2:ℕ) ≠ 0)
  rw [h.eq] at hf this
  have hh := Nat.mul_le_mul_left p h.sep.le
  rw [sq p] at this
  omega

theorem Pair.radix_unit (h : Pair m n p q) : (radix n).Coprime n := by
  unfold radix
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_left
  exact Nat.coprime_two_left.mpr h.odd

theorem Pair.raw (h : Pair m n p q) (z : Bits) :
    Marked.base z ≡ value n z * radix n [MOD q] :=
  (represented h.odd.pos h.radix_unit).of_dvd (by rw [h.eq]; exact dvd_mul_left _ _)

/-- 一个字的所有性质都在同一个 n 上验证。 -/
def Late (m n : ℕ) (z : Bits) :=
  Bad m n z ∧ (Marked.base z).Coprime n ∧ (value n z).Coprime n

theorem Pair.late (h : Pair m n p q) {z : Bits} (hz : z.length = WordScan.width n.size)
    (hne : (value n z : ZMod q)^13 ≠ (value n z : ZMod q)) : Late m n z := by
  have hv : ¬ q ∣ value n z := by
    intro hd
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    apply hne
    rw [he,zero_pow (by decide : 13 ≠ 0)]
  have hc := (h.small.coprime_iff_not_dvd.mpr hv).symm
  have hd : q ∣ n := by rw [h.eq]; exact dvd_mul_left _ _
  have hr := Nat.Coprime.of_dvd_right hd h.radix_unit
  have hx : (Marked.base z).Coprime q := by
    have hh := h.raw z
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec q]
    rw [Nat.ModEq] at hh
    rw [hh,← Nat.gcd_rec,Nat.gcd_comm]
    exact (hc.mul_left hr).gcd_eq_one
  have ht := Frame.raw_base (by have := h.start; have := h.big; omega : 2048 ≤ n.size) hz
  have hw : (Marked.base z).Coprime n := by
    rw [h.eq,Nat.coprime_mul_iff_right]
    exact ⟨(h.large.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht.1 (h.raw_lt hz))).symm,hx⟩
  have ha : (value n z).Coprime n := by
    have hu : Marked.base z ≡ value n z * radix n [MOD n] := represented h.odd.pos h.radix_unit
    have hh : (value n z*radix n).Coprime n := by
      rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec n]
      rw [Nat.ModEq] at hu
      rw [← hu,← Nat.gcd_rec,Nat.gcd_comm]
      exact hw.gcd_eq_one
    exact (Nat.coprime_mul_iff_left.mp hh).1
  have hm : ¬ (value n z)^12 ≡ 1 [MOD q] := by
    intro eq
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at eq
    exact hne (by rw [pow_succ,eq,one_mul])
  have live : Dispatch.reached 16384 m n z := by
    refine ⟨h.big,h.odd,hz,decide_eq_false ?_⟩
    intro eq
    apply hm
    apply Nat.ModEq.cancel_right_of_coprime hx.symm.gcd_eq_one
    rw [one_mul]
    exact eq.of_dvd hd
  refine ⟨by_factor h.start live hd h.small.one_lt ?_,hw,ha⟩
  intro eq
  apply hm
  apply (h.reduce hc).symm.trans
  rwa [Nat.ModEq,Nat.mod_eq_of_lt h.small.one_lt]

theorem Late.calls {z : Bits} (h : Late m n z) (hm : 131072 ≤ m) (hd : 6 ∣ n-1)
    (auth : ℕ → Bool) (l : List ℕ) :
    ShortOrder.Prefix.Reuse.test auth n (value n z) (2::l) =
        ⟨false,[(n-1)/2],[],none⟩ ∧
    LiftReuse.test auth n (value n z) l = ⟨false,[(n-1)/6],[],none⟩ :=
  ⟨half h.1 hm auth (fun _ => l),LiftReuse.failed hm h.1 hd auth l⟩

end BitRace.Replay.Composite.Semiprime
