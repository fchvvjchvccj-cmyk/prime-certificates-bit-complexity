import tools.e3.BlockShape

/-! 任意奇块宽可以制造避开小因子且通过底数二强测试的合数。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open Finset

theorem odd_rep (hh : 2 ≤ h) (lt : h < r) : Odd (rep h r) := by
  have e := one (show 0 < h by omega) r
  have even := dvd_pow_self 2 (Nat.mul_pos (show 0 < h by omega) (show 0 < r by omega)).ne'
  rw [← e] at even
  apply Nat.odd_iff.mpr
  by_contra bad
  have z : 2 ∣ rep h r := by omega
  have := z.trans (dvd_mul_left (rep h r) (2^h-1))
  omega

theorem index (hh : 2 ≤ h) (pr : r.Prime) (big : 2^h < r) : rep h r ≡ 1 [MOD r] := by
  have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : h ≠ 0)
  have a := Nat.ModEq.pow_card_sub_one_eq_one pr
    ((pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2^h) big)).symm)
  have b := a.mul_right (2^h)
  rw [← pow_succ,Nat.sub_add_cancel pr.one_lt.le,one_mul,← pow_mul,
      ← one (by omega) r] at b
  apply Nat.ModEq.cancel_left_of_coprime
    (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2^h-1) (by omega)))
  rw [mul_one]
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by
    rw [Nat.sub_add_cancel pos.le];exact b)

theorem part (hh : 2 ≤ h) (oh : Odd h)
    (gap : ((2^h-1)*h).totient ∣ r-1) (hr : 1 ≤ r) : rep h r ≡ 1 [MOD h] := by
  have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : h ≠ 0)
  have even := dvd_pow_self 2 (by omega : h ≠ 0)
  have cp : Nat.Coprime 2 ((2^h-1)*h) :=
    Nat.coprime_two_left.mpr ((Nat.odd_iff.mpr (by omega : (2^h-1)%2 = 1)).mul oh)
  obtain ⟨d,hd⟩ := gap
  have exp : (2^h)^(r-1) ≡ 1 [MOD (2^h-1)*h] := by
    rw [hd,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient (cp.pow_left h)).pow d
  have b := exp.mul_right (2^h)
  rw [← pow_succ,Nat.sub_add_cancel hr,one_mul,← pow_mul,← one (by omega) r] at b
  apply Nat.ModEq.mul_left_cancel' (by omega : 2^h-1 ≠ 0)
  rw [mul_one]
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by rw [Nat.sub_add_cancel pos.le];exact b)

theorem strong (hh : 2 ≤ h) (oh : Odd h) (pr : r.Prime) (big : 2^h < r)
    (gap : ((2^h-1)*h).totient ∣ r-1)
    {u s : ℕ} (split : rep h r-1 = u*2^s) : 2^u ≡ 1 [MOD rep h r] := by
  have lt : h < r := (Nat.lt_two_pow_self (n:=h)).trans big
  have pos : 1 ≤ rep h r := (show 0 < (2:ℕ)^r by positivity).trans_le (low hh lt)
  have hd := (Nat.modEq_iff_dvd' pos).mp (part hh oh gap pr.one_lt.le).symm
  have rd := (Nat.modEq_iff_dvd' pos).mp (index hh pr big).symm
  have cp := (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<h) lt)).symm
  have both := cp.mul_dvd_of_dvd_of_dvd hd rd
  rw [split] at both
  have co := (Nat.coprime_two_right.mpr (oh.mul (pr.odd_of_ne_two (by omega)))).pow_right s
  obtain ⟨j,rfl⟩ := co.dvd_of_dvd_mul_right both
  have base : 2^(h*r) ≡ 1 [MOD rep h r] := by
    rw [← one (by omega) r]
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ (2^h-1)*rep h r+1)).mpr
      (by rw [Nat.add_sub_cancel];exact dvd_mul_left _ _ ) |>.symm
  rw [pow_mul]
  simpa only [one_pow] using base.pow j

end BitRace.Replay.Composite.Early
