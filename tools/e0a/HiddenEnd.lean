import HiddenLocal

/-! 从两个标量和两项有限约数排除得到条件素性。 -/
namespace BitRace.Hidden

theorem auxAll {C h r : ℕ} (pr : r.Prime) (div : r ∣ C) (free : ¬3 ∣ C)
    (z : ZMod C) (ok : (z^(3^h))^2+z^(3^h)+1=0) :
    r ≡ 1 [MOD 3^(h+1)] := by
  have nr : r ≠ 3 := by intro a; subst r; exact free div
  have nz : (3:ZMod r) ≠ 0 := by
    have e : ¬ r ∣ 3 := fun d => nr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp d)
    exact_mod_cast (show ((3:ℕ):ZMod r) ≠ 0 from
      fun a => e ((ZMod.natCast_eq_zero_iff _ _).mp a))
  have hr := congrArg (ZMod.castHom div (ZMod r)) ok
  simp only [map_pow,map_add,map_one,map_zero] at hr
  exact ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr (ternary pr nz _ hr).2).symm

theorem criterion {n s k h : ℕ} (pos : 1<n)
    (split : n+1=2^(s+1)*(2*k+1)) (free : ¬3 ∣ 2*k+1)
    (z : ZMod (2*k+1)) (ok : (z^(3^h))^2+z^(3^h)+1=0)
    (t : ZMod n) (test : W (D t (2^s)) k=0)
    (first : ∀ x : ℕ, 1<x → x ∣ (2*k+1) → x ≡ 1 [MOD 3^(h+1)] → x^10 ≤ (2*k+1)^3 → False)
    (second : ∀ x : ℕ, 1<x → x<n → x ∣ n →
      ∀ e : ℕ, e ∣ 2*k+1 → (2*k+1)^3 < e^10 → ¬ x ≡ 1 [MOD 2^(s+1)*e]) :
    n.Prime := by
  apply finish pos split _ _ second
  · intro r pr div
    exact lt_of_not_ge (first r pr.one_lt div (auxAll pr div free z ok))
  · intro p pr div
    exact allPrimes pr div split t test

theorem detect {F C x : ℕ} (xp : 1 < x) (cp : 0 < C) :
    (∃ e, e ∣ C ∧ C^3 < e^10 ∧ x ≡ 1 [MOD F*e]) ↔
      F ∣ x-1 ∧ C^3 < (Nat.gcd ((x-1)/F) C)^10 := by
  constructor
  · rintro ⟨e,d,l,u⟩
    have a := (Nat.modEq_iff_dvd' xp.le).mp u.symm
    have b := Nat.dvd_div_of_mul_dvd a
    have v := Nat.dvd_gcd b d
    exact ⟨dvd_trans (dvd_mul_right _ _) a,
      l.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ cp) v) _)⟩
  · rintro ⟨a,b⟩
    refine ⟨_,Nat.gcd_dvd_right _ _,b,((Nat.modEq_iff_dvd' xp.le).mpr ?_).symm⟩
    have h := Nat.mul_dvd_mul_left F (Nat.gcd_dvd_left ((x-1)/F) C)
    rwa [Nat.mul_div_cancel' a] at h

end BitRace.Hidden
