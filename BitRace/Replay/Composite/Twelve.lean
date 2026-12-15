import BitRace.Replay.Composite.ShortWord

namespace BitRace.Replay.Composite.ShortWord

open BitRace.EF.Criterion

def number (a : ℕ) := (a^2+1)*(a^3+1)

variable {a m : ℕ}

theorem big (ha : 5 ≤ a) : a^4 < number a ∧ 12^3 ≤ number a := by
  have h := Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 4 ≤ 5)
  unfold number
  have h₁ := Nat.pow_le_pow_left ha 5
  constructor
  · nlinarith
  · nlinarith

theorem twelve (ha : 5 ≤ a) : orderOf (a : ZMod (number a)) = 12 := by
  have hn := (big ha).1
  have h₀ : 1 < a^4 := one_lt_pow₀ (by omega) (by decide)
  have hd : number a ∣ a^12-1 := by
    have h₁ : a^3+1 ∣ a^6-1 := by
      refine ⟨a^3-1,?_⟩
      rw [Nat.mul_sub,mul_one]
      have : (a^3+1)*a^3 = a^6+a^3 := by ring
      omega
    have h₂ : a^2+1 ∣ a^6+1 := by
      refine ⟨a^4+1-a^2,?_⟩
      rw [Nat.mul_sub]
      have : (a^2+1)*(a^4+1) = a^6+1+(a^2+1)*a^2 := by ring
      omega
    rw [show a^12-1 = (a^6+1)*(a^6-1) by
      rw [Nat.mul_sub,mul_one]
      have : (a^6+1)*a^6 = a^12+a^6 := by ring
      omega]
    exact Nat.mul_dvd_mul h₂ h₁
  apply orderOf_eq_of_pow_and_pow_div_prime
  · exact power_one_iff.mpr ((Nat.modEq_iff_dvd' (Nat.one_le_pow 12 a (by omega))).mpr hd).symm
  intro q hq hqd hh
  have he := power_one_iff.mp hh
  have hq' : q = 2 ∨ q = 3 := by
    have h := hq.dvd_mul.mp (show q ∣ 2*6 from hqd)
    rcases h with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · exact (hq.dvd_mul.mp (show q ∣ 2*3 from h)).imp
        (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
  rcases hq' with rfl|rfl
  · change a^6 ≡ 1 [MOD number a] at he
    have hdv := (Nat.modEq_iff_dvd' (Nat.one_le_pow 6 a (by omega))).mp he.symm
    rw [number,mul_comm,show a^6-1 = (a^3+1)*(a^3-1) by
      rw [Nat.mul_sub,mul_one]
      have : (a^3+1)*a^3 = a^6+a^3 := by ring
      omega] at hdv
    have hm := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdv
    have hh' : a^2+1 ∣ a+1 := by
      have ht := dvd_mul_right (a^2+1) a
      rw [show (a^2+1)*a = (a^3-1)+(a+1) by
        have : (a^2+1)*a = a^3+a := by ring
        have : 0 < a^3 := by positivity
        omega] at ht
      exact (Nat.dvd_add_iff_right hm).mpr ht
    have := Nat.le_of_dvd (by omega) hh'
    nlinarith
  · change a^4 ≡ 1 [MOD number a] at he
    rw [Nat.ModEq,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (by omega : 1 < number a)] at he
    omega

theorem short_main (ha : 5 ≤ a) (he : a%2 = 0) (ht : 3 ∣ a) :
    12 ∣ number a-1 ∧ a^(number a-1)%number a = 1 ∧
    (∃ i < 2^width (number a).size, a = 1+i) ∧ 12^3 ≤ number a ∧ ¬ (number a).Prime := by
  have hl := (big ha).1
  have h₃ := Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 3 ≤ 4)
  have hd : 12 ∣ number a-1 := by
    have h : 6 ∣ a := by omega
    obtain ⟨u,hu⟩ := h
    rw [show number a-1=a^2*(a^3+a+1) by
      unfold number
      rw [show (a^2+1)*(a^3+1)=a^2*(a^3+a+1)+1 by ring,Nat.add_sub_cancel]]
    exact dvd_mul_of_dvd_left (by rw [hu,mul_pow]; exact dvd_mul_of_dvd_left (by decide) _) _
  have hm : a^(number a-1)%number a = 1 := by
    have h := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf (a : ZMod (number a)) ∣ number a-1 by rw [twelve ha]; exact hd))
    have := (big ha).2
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < number a)] at h
  refine ⟨hd,hm,fits (by omega) (by omega), (big ha).2,?_⟩
  intro hp
  have hlt : a^2+1 < number a := lt_mul_of_one_lt_right (by positivity)
    (Nat.lt_add_of_pos_left (by positivity))
  rcases (Nat.dvd_prime hp).mp (dvd_mul_right (a^2+1) (a^3+1)) with h|h <;> nlinarith

end BitRace.Replay.Composite.ShortWord
