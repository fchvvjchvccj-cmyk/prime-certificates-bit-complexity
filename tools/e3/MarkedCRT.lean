import Mathlib

/-! 在任意标记字区间内同时控制两个因子上的余数。 -/
namespace BitRace.Replay.Composite.MarkedCRT

variable {d e n w R X a : ℕ}

theorem choose (hd : Odd d) (he : Odd e) (hc : d.Coprime e)
    (hw : d*e ≤ 2^w) (R : ℕ) :
    ∃ y, 2^w ≤ y ∧ y < 2^(w+1) ∧ d ∣ 8*y+3 ∧ 8*y+3 ≡ 2*R [MOD e] := by
  have h : Nat.Coprime 8 (d*e) := (Nat.coprime_two_left.mpr (hd.mul he)).pow_left 3
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder hc 0 (2*R)
  obtain ⟨r,hr,hs⟩ := Nat.chineseRemainder h 3 u
  let M := 8*(d*e)
  let A := 8*2^w
  have hp : 0 < M := by have := hd.pos; have := he.pos; unfold M; positivity
  let t := (r+M-A%M)%M
  have lt : t < M := Nat.mod_lt _ hp
  have eq : A+t ≡ r [MOD M] := by
    rw [Nat.ModEq]
    unfold t
    rw [Nat.add_mod_mod,Nat.add_mod A, Nat.add_mod_mod,
      Nat.add_sub_of_le (by have := Nat.mod_lt A hp; omega),Nat.add_mod_right]
  have h8 := (eq.of_dvd (dvd_mul_right 8 _)).trans hr
  have hm := (eq.of_dvd (dvd_mul_left (d*e) 8)).trans hs
  rw [Nat.ModEq] at h8
  norm_num at h8
  let y := (A+t)/8
  have hx : 8*y+3 = A+t := by unfold y; omega
  refine ⟨y,by unfold A at hx; omega,?_,?_,?_⟩
  · rw [pow_succ]
    unfold A at hx
    unfold M at lt
    omega
  · rw [hx]
    exact Nat.modEq_zero_iff_dvd.mp ((hm.of_dvd (dvd_mul_right _ _)).trans hu)
  · rw [hx]
    exact (hm.of_dvd (dvd_mul_left _ _)).trans hv

theorem escapes (he : e ∣ n) (hl : 8190 < e) (hc : R.Coprime n)
    (hx : X ≡ 2*R [MOD e]) (ha : X ≡ a*R [MOD n]) :
    ¬ a^12*X ≡ X [MOD n] := by
  have hu := Nat.Coprime.of_dvd_right he hc
  have hg : a ≡ 2 [MOD e] :=
    Nat.ModEq.cancel_right_of_coprime hu.symm.gcd_eq_one ((ha.of_dvd he).symm.trans hx)
  intro h
  have hr := ((hg.pow 12).mul hx).symm.trans ((h.of_dvd he).trans hx)
  rw [← mul_assoc] at hr
  have hf := Nat.ModEq.cancel_right_of_coprime hu.symm.gcd_eq_one hr
  rw [Nat.ModEq] at hf
  rw [Nat.mod_eq_of_lt (by omega : 2 < e)] at hf
  have : e ∣ 8190 := by
    have := Nat.div_add_mod 8192 e
    refine ⟨8192/e,?_⟩
    norm_num at hf
    omega
  have := Nat.le_of_dvd (by decide : 0 < 8190) this
  omega

theorem nonunit (hn : 0 < n) (hd : d ∣ n) (hl : 1 < d) (hc : R.Coprime n)
    (hx : d ∣ X) (ha : X ≡ a*R [MOD n]) {i : ℕ} (hi : 0 < i) :
    a^i%n ≠ 1 ∧ a^i%n ≠ n-1 := by
  have hv : d ∣ a*R := Nat.modEq_zero_iff_dvd.mp
    ((ha.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hx))
  have hg := (Nat.Coprime.of_dvd_right hd hc).symm.dvd_of_dvd_mul_right hv
  have hp : d ∣ a^i%n := (Nat.dvd_mod_iff hd).mpr (hg.trans (dvd_pow_self _ hi.ne'))
  constructor
  · intro he
    rw [he] at hp
    have := Nat.eq_one_of_dvd_one hp
    omega
  · intro he
    rw [he] at hp
    have := Nat.eq_one_of_dvd_one (show d ∣ 1 by
      have h := Nat.dvd_sub hd hp
      rwa [show n-(n-1) = 1 by omega] at h)
    omega

end BitRace.Replay.Composite.MarkedCRT
