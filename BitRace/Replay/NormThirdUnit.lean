import BitRace.Replay.NormThird

/-! 用常数 1808989 消去大数互素检查。每个 t 对应 j=16+18t。 -/
namespace BitRace.NormOrbit.Third

def depth (t : ℕ) := 16+18*t
def base (t : ℕ) := 2^depth t
def coeff (x : ℕ) := 18*x^2+679
def candidate (x : ℕ) := evenPart x ^ 2 - 37*oddPart x ^ 2
def value (t : ℕ) := candidate (base t)

theorem square (t : ℕ) : base t ^ 2=4^depth t := by
  rw [base,←pow_mul,mul_comm,pow_mul];rfl

theorem certificate (x : ℕ) :
    36*evenPart x + 1808989 = coeff x * (18*x^2+3343) := by
  unfold evenPart coeff;ring

theorem period (t : ℕ) : coeff (base t) ≡ coeff (base (t%136)) [MOD 1808989] := by
  rw [coeff,coeff,square,square,depth,depth,pow_add,pow_add,pow_mul,pow_mul]
  apply Nat.ModEq.add_right
  apply Nat.ModEq.mul_left
  apply Nat.ModEq.mul_left
  conv_lhs => rw [← Nat.mod_add_div t 136,pow_add,pow_mul]
  have h : (4^18)^136 ≡ 1 [MOD 1808989] := by decide +kernel
  simpa only [one_pow,mul_one] using (h.pow (t/136)).mul_left ((4^18)^(t%136))

set_option maxRecDepth 4096 in
theorem residue (t : ℕ) : (coeff (base t)).Coprime 1808989 := by
  have test : ∀ i : Fin 136, (18*4^(16+18*i.val)+679).Coprime 1808989 := by decide +kernel
  have s := test ⟨t%136,Nat.mod_lt _ (by decide)⟩
  have cp : (coeff (base (t%136))).Coprime 1808989 := by
    rw [coeff,square,depth]
    exact s
  have eq := period t
  rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec] at cp ⊢
  unfold Nat.ModEq at eq
  rwa [eq]

theorem invertible {x : ℕ} (cp : (coeff x).Coprime 1808989)
    (pos : 37*oddPart x ^ 2 ≤ evenPart x ^ 2) : (coeff x).Coprime (candidate x) := by
  apply Nat.coprime_of_dvd
  intro p hp d dv
  have b : p ∣ oddPart x := dvd_mul_of_dvd_right d _
  have e : p ∣ evenPart x ^ 2 := by
    have a := dvd_add dv (dvd_mul_of_dvd_right (dvd_trans b (dvd_pow_self _ (by decide : (2:ℕ)≠0))) 37)
    rwa [candidate,Nat.sub_add_cancel pos] at a
  have g := dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow e) 36
  have z : p ∣ 1808989 := (Nat.dvd_add_right g).mp (by
    rw [certificate];exact dvd_mul_of_dvd_left d _)
  exact hp.ne_one ((Nat.coprime_self _).mp ((cp.of_dvd_left d).of_dvd_right z))

theorem unit (t : ℕ) (odd : Odd (value t))
    (pos : 37*oddPart (base t) ^ 2 ≤ evenPart (base t) ^ 2) :
    (oddPart (base t)).Coprime (value t) := by
  have cp := Nat.coprime_two_left.mpr odd
  exact (cp.mul_left (cp.pow_left (depth t))).mul_left (invertible (residue t) pos)

end BitRace.NormOrbit.Third
