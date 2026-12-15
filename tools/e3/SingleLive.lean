import tools.e3.SingleWord

/-! 在固定素因子上同时排除低阶前筛和总幂等式。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip
open BitRace.ShortOrder BitRace.Marked.MontGuard BitRace.EF.Criterion LiveReuse

variable {t i c m d : ℕ}

private theorem avoid (lo : 400 < c) (up : c ≤ 1327) :
    ((↑(c*81 : ℕ) : ZMod 65537)^4) ≠ 1 := by
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let x : ZMod 65537 := ↑(c*81 : ℕ)
  have exclude (a : ℕ) (ha : a=1 ∨ a=256) : x ≠ ↑a ∧ x ≠ -↑a := by
    unfold x
    rw [Ne,Ne,← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff,
      ZMod.natCast_eq_natCast_iff,Nat.ModEq]
    omega
  intro eq
  have e : (x^2)^2 = (1 : ZMod 65537)^2 := by rw [← pow_mul,one_pow];exact eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · have hx : x^2 = (↑(1 : ℕ) : ZMod 65537)^2 := by simpa using h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hx).elim (exclude 1 (.inl rfl)).1 (exclude 1 (.inl rfl)).2
  · have hx : x^2 = (↑(256 : ℕ) : ZMod 65537)^2 := h.trans (by decide +kernel)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hx).elim (exclude 256 (.inr rfl)).1 (exclude 256 (.inr rfl)).2

theorem escape {a k : ℕ} (lo : 400 < c) (up : c ≤ 1327)
    (ha : a ≡ c*81 [MOD 65537]) (hk : ¬ 8 ∣ k) : ¬ a^k ≡ 1 [MOD 65537] := by
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let x : ZMod 65537 := ↑(c*81 : ℕ)
  intro he
  have hh : x^k = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one,x] using
      (ZMod.natCast_eq_natCast_iff ..).mpr ((ha.symm.pow k).trans he)
  have hx : x ≠ 0 := by unfold x;rw [Ne,ZMod.natCast_eq_zero_iff];omega
  have dv : orderOf x ∣ 2^16 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have dj := orderOf_dvd_of_pow_eq_one hh
  rw [ej] at dj
  have hj : j ≤ 2 := le_of_not_gt fun gt => hk ((pow_dvd_pow 2 gt).trans dj)
  have dx : orderOf x ∣ 4 := by rw [ej];exact pow_dvd_pow 2 hj
  obtain ⟨s,hs⟩ := dx
  apply avoid lo up
  change x^4 = 1
  rw [hs,pow_mul,pow_orderOf_eq_one,one_pow]

theorem live (h : Period t) (hm : 131072 ≤ m) (ht : m ≤ t) (hi : i < 8) :
    ∃ z, Bad m (input t) z ∧ (Marked.base z).Coprime (input t) ∧
      (value (input t) z).Coprime (input t) ∧ Marked.base z%64/8 = i ∧
      (value (input t) z : ZMod (input t))^(2*(input t-1)) ≠ 1 := by
  obtain ⟨c,z,lo,up,hz,eq,gate⟩ := select h hi
  let n := input t
  have hn := h.eight
  have ho : Odd n := Nat.odd_iff.mpr (by unfold n;omega)
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ho
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented ho.pos cr
  have raw : (Marked.base z).Coprime n := by
    rw [eq,scale]
    exact (h.coprime (by omega) (by omega)).mul_left
      ((h.coprime (by decide) (by decide)).mul_left ((h.coprime (by decide) (by decide)).pow_left _))
  have cop : (value n z).Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
      (show (value n z*radix n).Coprime n from ha.gcd_eq.symm.trans raw)
  have hr : radix n ≡ 1 [MOD 65537] := by
    simpa only [one_pow,radix] using (show 2^16384 ≡ 1 [MOD 65537] by decide +kernel).pow
      (limbs n.size 16384)
  have hv : value n z ≡ c*81 [MOD 65537] := by
    have hh := (ha.of_dvd h.dv).trans (hr.mul_left _)
    rw [mul_one,eq,scale] at hh
    have hw := ((h.pow (m:=65537) (by decide) le_rfl (by decide) 3).mul_left 81).mul_left c
    exact hh.symm.trans hw
  have reach : Dispatch.reached 16384 m n z := by
    refine ⟨ht.trans h.large.le,ho,hz,decide_eq_false ?_⟩
    intro hit
    have e : value n z^12 ≡ 1 [MOD n] :=
      Nat.ModEq.cancel_right_of_coprime raw.symm.gcd_eq_one (by rw [one_mul];exact hit)
    exact escape lo up hv (by decide) (e.of_dvd h.dv)
  have strong : (value n z : ZMod n)^(2*(n-1)) ≠ 1 := by
    rw [Ne,← Nat.cast_pow,← Nat.cast_one (R := ZMod n),ZMod.natCast_eq_natCast_iff]
    exact fun eq => escape lo up hv (k:=2*(n-1)) (by unfold n;omega) (eq.of_dvd h.dv)
  refine ⟨z,by_factor hm reach h.dv (by decide) ?_,raw,cop,gate,strong⟩
  intro fail
  exact escape lo up hv (k:=n-1) (by unfold n;omega) fail

end BitRace.Replay.Composite.SingleLate
