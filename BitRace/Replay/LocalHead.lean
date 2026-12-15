import BitRace.AccumulateRace

/-! Shift comparisons need no supplied bias target. Power
permutations preserve the exact digit sum even over a composite
ring. If all slots agree, coprimality fixes that common residue. -/
namespace BitRace.PowerClass.Shift.Packed.LocalTest
open Finset Polynomial
variable {n h U a : ℕ} [NeZero h]

theorem mass (x y : ZMod h → ℕ) (sx : Flat U x) (sy : Flat U y) :
    ∑ i, cyc x y i = h*(h*U^2) := by
  unfold cyc
  rw [sum_comm]
  have slide (j : ZMod h) : ∑ i, y (i-j) = h*U :=
    (Equiv.sum_comp (Equiv.subRight j) y).trans sy.2
  simp only [← mul_sum,slide,← sum_mul,sx.2]
  ring

theorem fixed (x y : ZMod h → ℕ) (sx : Flat U x) (sy : Flat U y)
    (cp : n.Coprime h) (z : ℕ) (eq : ∀ i, cyc x y i ≡ z [MOD n]) :
    z ≡ h*U^2 [MOD n] := by
  have item (i) : ((cyc x y i:ℕ):ZMod n)=(z:ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eq i)
  have e := congrArg (Nat.cast : ℕ → ZMod n) (mass x y sx sy)
  simp only [Nat.cast_sum,item,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at e
  have hit : h*z ≡ h*(h*U^2) [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    exact e
  exact Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one hit

theorem anchor (x y : ZMod h → ℕ) (sx : Flat U x) (sy : Flat U y) (cp : n.Coprime h)
    (j : ZMod h) :
    (∀ i, cyc x y i ≡ cyc x y j [MOD n]) ↔ (∀ i, cyc x y i ≡ h*U^2 [MOD n]) :=
  ⟨fun same i => (same i).trans (fixed x y sx sy cp _ same),
    fun same i => (same i).trans (same j).symm⟩

theorem cap (x y : ZMod h → ℕ) (sx : Flat U x) (sy : Flat U y) (j : ZMod h) :
    cyc x y j ≤ 2*h*U^2 := by
  unfold cyc
  have le := sum_le_sum (s:=univ) (f:=fun i => x i*y (j-i)) (g:=fun i => x i*(2*U))
    (fun i _ => Nat.mul_le_mul_left _ (sy.1 (j-i)))
  rw [← sum_mul,sx.2] at le
  exact le.trans_eq (by ring)

omit [NeZero h] in
theorem halfBound (hp : 0 < n) :
    2*h*(h*2^((n.size+1)/2))^2 ≤ 8*h^3*n := by
  have live : 0 < n.size := Nat.lt_size.mpr (by omega)
  have hi := Nat.lt_size.mp (show n.size-1<n.size by omega)
  have low : (2^((n.size+1)/2))^2 ≤ 2^(n.size-1)*4 := by
    rw [← pow_mul,show 4=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e := Nat.mul_le_mul_left (2*h^3) (low.trans (Nat.mul_le_mul_right 4 hi))
  nlinarith only [e]

end BitRace.PowerClass.Shift.Packed.LocalTest


/-! For odd n the low K bits determine the quotient in a
symmetric bounded interval once 2*A is strictly below 2^K. -/
namespace BitRace.PowerClass.Shift.Packed.LocalTest
open EF.Criterion.MulDigit
variable {x y n A K : ℕ}

theorem lift (hp : 0<n) (hx : x ≤ A*n) (hy : y ≤ A*n) :
    x ≡ y [MOD n] ↔ ∃ q ≤ 2*A, x+A*n=y+q*n := by
  constructor
  · intro eq
    have step : y ≡ x+A*n [MOD n] := by
      unfold Nat.ModEq at *
      rw [Nat.add_mul_mod_self_right,eq]
    obtain ⟨q,r⟩ := (Nat.modEq_iff_dvd' (by omega : y≤x+A*n)).mp step
    have hit : x+A*n=y+q*n := by rw [mul_comm q n];omega
    refine ⟨q,?_,hit⟩
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc,two_mul]
    omega
  · rintro ⟨q,_,eq⟩
    exact (show x%n=y%n by
      have e := congrArg (·%n) eq
      simpa only [Nat.add_mul_mod_self_right] using e)

def choice (K A x y n q : ℕ) :=
  (x%2^K + A*(n%2^K)) % 2^K = (y%2^K + q*(n%2^K)) % 2^K

theorem choice_iff {q : ℕ} :
    choice K A x y n q ↔ x+A*n ≡ y+q*n [MOD 2^K] := by
  simp only [choice,Nat.ModEq,Nat.mod_add_mod]
  rw [← Nat.add_mod_mod x (A*(n%2^K)),Nat.mul_mod_mod,Nat.add_mod_mod,
    ← Nat.add_mod_mod y (q*(n%2^K)),Nat.mul_mod_mod,Nat.add_mod_mod]

theorem unique (odd : Odd n) (cap : 2*A < 2^K) {q r : ℕ} (a : q ≤ 2*A) (b : r ≤ 2*A)
    (l : choice K A x y n q) (u : choice K A x y n r) : q=r := by
  have eq := (choice_iff.mp l).symm.trans (choice_iff.mp u)
  have cp : (2^K).Coprime n := (Nat.coprime_two_left.mpr odd).pow_left K
  have test : q*n ≡ r*n [MOD 2^K] := Nat.ModEq.add_left_cancel' _ eq
  exact (Nat.ModEq.cancel_right_of_coprime cp.gcd_eq_one test).eq_of_lt_of_lt
    (a.trans_lt cap) (b.trans_lt cap)

end BitRace.PowerClass.Shift.Packed.LocalTest
