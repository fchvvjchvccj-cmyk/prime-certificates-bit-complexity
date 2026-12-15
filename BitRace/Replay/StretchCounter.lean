import BitRace.Replay.StretchPairCap

/-! An infinite negative control for the local degree ticket. These odd
composites carry genuine monic cuts at nineteen. Even the two raw
Montgomery low-order screens and one fixed small-prime observer miss
them. This is not an obstruction to stronger observers or a global test. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Check

def power (k : ℕ) := 15 + 11385*k
def atom (k : ℕ) := (2^16384)^power k
def witness (k : ℕ) := norm (atom k)
def columns (k : ℕ) := 2*power k+1
def radix (k : ℕ) := (2^16384)^columns k

variable {k : ℕ}

theorem cyclic_atom {m b a period repetitions : ℕ}
    (base : 2^16384 ≡ b [MOD m]) (first : b^15 ≡ a [MOD m])
    (again : b^period ≡ 1 [MOD m]) (length : 11385=period*repetitions) (k : ℕ) :
    atom k ≡ a [MOD m] := by
  unfold atom power
  rw [length,Nat.mul_assoc,pow_add,pow_mul]
  have l := (base.pow 15).trans first
  have r := ((base.pow period).trans again).pow (repetitions*k)
  simpa only [one_pow,mul_one] using l.mul r

theorem atom139 (k : ℕ) : atom k ≡ 125 [MOD 139] :=
  cyclic_atom (b:=49) (period:=69) (repetitions:=165)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) k

theorem atom_small (k : ℕ) : atom k ≡ 59984926 [MOD 111546435] :=
  cyclic_atom (b:=13408411) (period:=495) (repetitions:=23)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) k

theorem norm_output {m a : ℕ} (h : atom k ≡ a [MOD m]) :
    witness k ≡ (2+38*a)^2+19 [MOD m] :=
  (((Nat.ModEq.refl 2).add (h.mul_left 38)).pow 2).add (Nat.ModEq.refl 19)

theorem divisor (k : ℕ) : 139 ∣ witness k :=
  Nat.dvd_of_mod_eq_zero ((norm_output (atom139 k)).trans
    (by decide +kernel : (2+38*125)^2+19 ≡ 0 [MOD 139]))

theorem small_clear (k : ℕ) : (witness k).Coprime 111546435 := by
  have low : witness k % 111546435 = 43650224 :=
    (norm_output (atom_small k)).trans
      (by decide +kernel : (2+38*59984926)^2+19 ≡ 43650224 [MOD 111546435])
  rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,low]
  decide +kernel

theorem radix139 (k : ℕ) : radix k ≡ 13 [MOD 139] := by
  have hb : 2^16384 ≡ 49 [MOD 139] := by decide +kernel
  rw [radix,columns,pow_succ,mul_comm 2,pow_mul]
  exact (((atom139 k).pow 2).mul hb).trans (by decide +kernel)

theorem blocked {x y n : ℕ} (div : 139 ∣ n) (raw : x=19 ∨ x=27) (scaled : x ≡ y * radix k [MOD n]) :
    ¬ y^12*x ≡ x [MOD n] := by
  intro screened
  have h : x ≡ y * 13 [MOD 139] :=
    (scaled.of_dvd div).trans ((radix139 k).mul_left _)
  have eq : x^12*x ≡ x*13^12 [MOD 139] := calc
    _ ≡ (y*13)^12*x [MOD 139] := (h.pow _).mul_right _
    _ = (y^12*x)*13^12 := by rw [mul_pow,mul_right_comm]
    _ ≡ x*13^12 [MOD 139] := (screened.of_dvd div).mul_right _
  rcases raw with rfl | rfl
  · exact (by decide +kernel : ¬ 19^12*19 ≡ 19*13^12 [MOD 139]) eq
  · exact (by decide +kernel : ¬ 27^12*27 ≡ 27*13^12 [MOD 139]) eq

theorem remains {x y : ℕ} (raw : x=19 ∨ x=27) (scaled : x ≡ y * radix k [MOD witness k]) :
    ¬ y^12*x ≡ x [MOD witness k] :=
  blocked (divisor k) raw scaled

theorem form (k : ℕ) : witness k = 23+152*atom k+1444*atom k^2 := by
  unfold witness norm root
  ring

theorem large (k : ℕ) : 139 < witness k := by
  have live : 0 < atom k := by unfold atom;positivity
  rw [form]
  omega

theorem composite (k : ℕ) : ¬ (witness k).Prime := by
  intro prime
  rcases (Nat.dvd_prime prime).mp (divisor k) with bad|bad
  · contradiction
  · exact (large k).ne bad

theorem low_three (k : ℕ) : witness k % 8 = 7 := by
  have div : 8 ∣ atom k := by
    have first : 8 ∣ (2:ℕ)^16384 := by decide +kernel
    have many : 0 < power k := by unfold power;omega
    exact first.trans (dvd_pow_self _ many.ne')
  have zero : atom k ≡ 0 [MOD 8] := Nat.mod_eq_zero_of_dvd div
  exact (norm_output zero).trans (by decide +kernel : (2+38*0)^2+19 ≡ 7 [MOD 8])

theorem odd (k : ℕ) : Odd (witness k) := by
  rw [Nat.odd_iff]
  have low := low_three k
  omega

theorem gaps (k g : ℕ) :
    witness k ≠ 2^(g+1)*(2^(g+1)*1+1)+1 := by
  cases g with
  | zero =>
    have huge := large k
    change witness k ≠ 7
    omega
  | succ g =>
    have four : 4 ∣ (2:ℕ)^(g+1+1) :=
      pow_dvd_pow 2 (by omega : 2 ≤ g+1+1)
    have divisible := four.trans (dvd_mul_right _ ((2:ℕ)^(g+1+1)*1+1))
    have low := low_three k
    omega

theorem invertible {n : ℕ} (ho : Odd n) (K J : ℕ) : ((2^K)^J).Coprime n :=
  ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left J

theorem marked {x : ℕ} (raw : x=19 ∨ x=27) (k : ℕ) :
    ¬ ((x : ZMod (witness k))*(radix k : ZMod (witness k))⁻¹).val^12*x ≡ x [MOD witness k] := by
  let : NeZero (witness k) := ⟨(odd k).pos.ne'⟩
  have cop : (radix k).Coprime (witness k) := by
    rw [radix]
    exact invertible (odd k) 16384 (columns k)
  apply remains raw
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc,
    mul_comm (_ : ZMod (witness k))⁻¹,ZMod.coe_mul_inv_eq_one _ cop,mul_one]

theorem bits (k : ℕ) : (witness k).size = 16384*(2*power k)+11 := by
  have pos : 1 ≤ atom k := Nat.one_le_iff_ne_zero.mpr (by unfold atom;positivity)
  have up : atom k ≤ atom k ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1 ≤ (2:ℕ))
  have sq : 2^(16384*(2*power k)) = atom k ^ 2 := by
    rw [atom,mul_comm 2,pow_mul,pow_mul]
  apply le_antisymm
  · rw [Nat.size_le,pow_add,sq,show (2:ℕ)^11=2048 by decide,form]
    omega
  · apply Nat.succ_le_of_lt
    rw [Nat.lt_size,pow_add,sq,show (2:ℕ)^10=1024 by decide,form]
    omega

theorem width (k : ℕ) : columns k = ((witness k).size+16384+1)/16384 := by
  rw [bits,columns]
  omega

theorem screen (k x : ℕ) (j : Slot) :
    Mux.inspect 16384 (columns k) (witness k) x j = .restricted := by
  obtain ⟨_,fit⟩ := stream_time (K:=16384) (columns k) (witness k) (by decide) (odd k).pos (width k)
  have step : power k = (14+11385*k)+1 := by unfold power;omega
  unfold witness atom at fit ⊢
  rw [step] at fit ⊢
  exact Mux.picks_norm (by decide +kernel) _ fit x j

theorem unbounded (lower : ℕ) :
    ∃ n J : ℕ, lower ≤ n.size ∧ J=(n.size+16384+1)/16384 ∧ Odd n ∧
      ¬ n.Prime ∧ n.Coprime 111546435 ∧ 139 ∣ n ∧
      (∀ g : ℕ, n ≠ 2^(g+1)*(2^(g+1)*1+1)+1) ∧
      (∀ x j, Mux.inspect 16384 J n x j = .restricted) ∧
      ∀ x y : ℕ, (x=19 ∨ x=27) → x ≡ y*(2^16384)^J [MOD n] →
        ¬ y^12*x ≡ x [MOD n] := by
  refine ⟨witness lower,columns lower,?_,width lower,odd lower,composite lower,
    small_clear lower,divisor lower,gaps lower,screen lower,?_⟩
  · rw [bits,power]
    omega
  · intro x y raw scaled
    exact remains raw scaled

end BitRace.PowerClass.Stretch.Nineteen.Check
