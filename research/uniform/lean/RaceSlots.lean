import RaceBands

/-! 第三十八轮。真实阶缺失、投影后保阶与余因子预算。 -/
namespace BitRace.Slots

theorem missing {M e : ℕ} (ls : List ℕ)
    (absent : ∀ p ∈ ls, Nat.Prime p ∧ ¬p ∣ e)
    (order : e ∣ M * ls.prod) : e ∣ M := by
  induction ls with
  | nil => simpa using order
  | cons l ls ih =>
    obtain ⟨prime, no⟩ := absent l (by simp)
    have h := (prime.coprime_iff_not_dvd.mpr no).symm
    rw [List.prod_cons, mul_comm l, ←mul_assoc] at order
    exact ih (fun p hp => absent p (by simp [hp])) (h.dvd_of_dvd_mul_right order)

theorem deletion {r M e n : ℕ} (ls : List ℕ)
    (absent : ∀ p ∈ ls, Nat.Prime p ∧ ¬p ∣ e)
    (order : e ∣ M * ls.prod) (test : n^e ≡ 1 [MOD r]) :
    n^M ≡ 1 [MOD r] := by
  obtain ⟨v,hv⟩ := missing ls absent order
  rw [hv,pow_mul]
  simpa using test.pow v

theorem signed {l e h d : ℕ} (pl : Nat.Prime l) (odd : ¬ l ∣ 2)
    (once : ¬ l ∣ h) (present : l ∣ e) (sign : e ∣ h*d*2) : l ∣ d := by
  exact (pl.dvd_mul.mp ((pl.dvd_mul.mp (present.trans sign)).resolve_right odd)).resolve_left once

theorem detect {l e a : ℕ} (pl : Nat.Prime l) (once : ¬l ∣ a)
    (ord : e ∣ a*l) : l ∣ e ↔ ¬ e ∣ a := by
  constructor
  · exact fun h t => once (h.trans t)
  · intro h
    by_contra ne
    exact h ((pl.coprime_iff_not_dvd.mpr ne).symm.dvd_of_dvd_mul_right ord)

theorem excess (L j : ℕ) (hj : 0 < j) :
    L+1 ≤ (L/j+1)*j ∧ (L/j+1)*j ≤ L+j := by
  have h := Nat.mod_add_div L j
  have g := Nat.mod_lt L hj
  rw [add_mul, one_mul, mul_comm (L/j)]
  omega

theorem exponent {L j k : ℕ} (hp : 0 < L) (hj : 0 < j) (small : j < L)
    (hk : k = L/j+1) :
    8*L+9 ≤ 8*(k*j)+1 ∧ 8*(k*j)+1 ≤ 16*L-7 ∧
    8*(L-j+1)+8*(k*j)+1 ≤ 16*L+9 := by
  subst k
  have h := excess L j hj
  omega

theorem capped {u v cost : ℕ} (a : cost+1 < u) (b : cost+1 < v) :
    cost < min u v - 1 := by omega

theorem traceShift {R : Type*} [CommRing R] (r x c s : R) :
    r*(x+c)-(s+r*c) = r*x-s := by ring

theorem twoBlocks :
    (1:ℚ)+2*(1600-2*795)/1000 < 1600/1000 ∧
    (1:ℚ)+2*(1200-3*395)/1000 < 1200/1000 ∧
    (2:ℚ)+410/1000+799/1000 < 321/100 ∧
    (2:ℚ)+810/1000+399/1000 < 321/100 ∧
    (1600:ℚ)/1000+2*799/1000 < 321/100 ∧
    (1:ℚ)+2*799/1000+410/1000 < 321/100 ∧
    (210:ℚ)/1000+795/1000 > 1 ∧ (610:ℚ)/1000+395/1000 > 1 := by
  norm_num

#print axioms missing
#print axioms deletion
#print axioms signed
#print axioms detect
#print axioms excess
#print axioms exponent
#print axioms capped
#print axioms traceShift
#print axioms twoBlocks
end BitRace.Slots
