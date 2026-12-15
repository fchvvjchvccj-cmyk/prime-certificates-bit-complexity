import BitRace.Replay.CentredCheck

/-! The explicit centered digit choice works once F exceeds
four times the cube of 2^ceil(b/10). Smaller bounds can be tested
directly on the digits. -/
namespace BitRace.Centred
variable {n L : ℕ} {N F D E : ℤ}

def base (n : ℕ) := 2^(DigitClass.rank n-1)
def threshold (n : ℕ) := 32*(base n)^3

theorem large (hb : 65 ≤ n.size) :
    8 ≤ threshold n ∧ threshold n ≤ n+1 ∧ n < (2*base n)^10 := by
  have rk : 7 ≤ DigitClass.rank n := by unfold DigitClass.rank;omega
  have form : threshold n = 2^((DigitClass.rank n-1)*3+5) := by
    rw [threshold,base,← pow_mul,pow_add,mul_comm]
    rfl
  have le := Nat.lt_size.mp (show (DigitClass.rank n-1)*3+5 < n.size by
    unfold DigitClass.rank;omega)
  have hi : 2^3 ≤ 2^((DigitClass.rank n-1)*3+5) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2*base n = 2^DigitClass.rank n := by
    rw [base,← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [e,form]
  exact ⟨hi,by omega,DigitClass.ceiling n⟩

theorem balance (fp : 0 < F) (dvd : F ∣ N-1) :
    ∃ D E : ℤ, N = 1+F*D+F^2*E ∧ 2* |D| ≤ F := by
  obtain ⟨r,eq⟩ := dvd
  let z := r+F/2
  have nz := Int.emod_nonneg z fp.ne'
  have low := Int.emod_lt_of_pos z fp
  refine ⟨z%F-F/2,z/F,?_,?_⟩
  · have h := Int.emod_add_mul_ediv z F
    unfold z at *
    linear_combination eq - F*h
  · rw [abs_eq_max_neg]
    omega

theorem room (hb : 65 ≤ n.size) (big : threshold n ≤ L) (sign : |N| = n)
    (rep : N = 1+(L:ℤ)*D+(L:ℤ)^2*E) (half : 2* |D| ≤ (L:ℤ)) :
    Form n N L D E (base n) := by
  let b : ℤ := base n
  obtain ⟨lo,_,up⟩ := large hb
  have low : (8:ℤ) ≤ L := by omega
  have pos : 0 < base n := by unfold base;positivity
  have one : 1 ≤ b := by unfold b;omega
  have high : 32*b^3 ≤ L := by unfold b;unfold threshold at big;exact_mod_cast big
  have wide : |N| < (2*b)^10 := by rw [sign];unfold b;exact_mod_cast up
  refine ⟨sign,rep,half,low,pos,?_,by nlinarith⟩
  have lead : (L:ℤ)^2* |E| ≤ |N|+(1+(L:ℤ)* |D|) := by
    rw [← abs_of_nonneg (show 0 ≤ (L:ℤ)^2 by positivity),← abs_mul,
      show (L:ℤ)^2*E = N-(1+(L:ℤ)*D) by rw [rep];ring]
    refine (abs_diff _ _).trans ?_
    gcongr
    simpa [abs_mul] using abs_add_le (1:ℤ) ((L:ℤ)*D)
  have power : (2*b)^10 ≤ (L:ℤ)^2*b^4 := by
    have hi := pow_le_pow_left₀ (by positivity) high 2
    convert mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ b^4) using 1
    ring
  have u : |E| < b^4+1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (L:ℤ)^2)
    nlinarith
  change 8* |E| < L*b
  nlinarith [mul_le_mul_of_nonneg_right high (by omega : 0 ≤ b),show 1 ≤ b^4 by
    exact one_le_pow₀ one]

end BitRace.Centred
