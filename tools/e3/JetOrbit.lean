import tools.e3.JetExample

/-! 在十列实际解码值上排除连续平方的正负一早退，并核对五列段账单。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (left right mode gap rows row_length stack_length xval yval saved count_eq countTime prepared Load loader pair hit low locate)
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def shortValue (c : Bool) := if c then 4903629 else 14524435

theorem actual_value (c : Bool) {v : ℕ}
    (h : Marked.base [c] ≡ v * 2^163840 [MOD ones exponent]) :
    v ≡ shortValue c [MOD modulus] := by
  have a := (h.of_dvd counter.1).mul_right (2^134554)
  rw [mul_assoc,← pow_add,show 163840+134554=exponent*2 by decide,pow_mul] at a
  have b := (period.pow 2).mul_left v
  rw [one_pow,mul_one] at b
  apply (a.trans b).symm.trans
  have eq := (residue_ok 2 modulus 18 134554 (by decide)).symm.mul_left (Marked.base [c])
  exact eq.trans (by cases c <;> decide +kernel)

theorem never_pm (c : Bool) {v : ℕ}
    (h : Marked.base [c] ≡ v * 2^163840 [MOD ones exponent]) (j : ℕ) :
    ¬ v^(2^j) ≡ 1 [MOD ones exponent] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD ones exponent] := by
  have unit : (shortValue c ^ 2)^24915899 ≡ 1 [MOD modulus] := by
    have a := residue_ok (shortValue c ^ 2) modulus 25 24915899 (by decide)
    rw [show residue (shortValue c ^ 2) modulus 25 24915899 = 1 by cases c <;> decide +kernel] at a
    exact a.symm
  let x := (↑(shortValue c ^ 2 : ℕ) : ZMod modulus)
  have ord (i : ℕ) : orderOf x ∣ i ↔ (shortValue c ^ 2)^i ≡ 1 [MOD modulus] := by
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  have bad (i : ℕ) (eq : v^(2^i) ≡ 1 [MOD ones exponent]) : False := by
    have a := ((actual_value c h).symm.pow _).trans (eq.of_dvd counter.1)
    have b : (shortValue c ^ 2)^(2^i) ≡ 1 [MOD modulus] := by
      rw [← pow_mul,mul_comm,pow_mul];simpa using a.pow 2
    have dv := Nat.dvd_gcd ((ord 24915899).mpr unit) ((ord (2^i)).mpr b)
    rw [((by decide : Nat.Coprime 24915899 2).pow_right i).gcd_eq_one] at dv
    exact (by cases c <;> decide +kernel : ¬(shortValue c ^ 2)^1 ≡ 1 [MOD modulus]) ((ord 1).mp dv)
  refine ⟨bad j,fun e => bad (j+1) ?_⟩
  rw [pow_succ,pow_mul,sq]
  have eq := e.mul_left (v^(2^j))
  rw [mul_add,mul_one,mul_zero] at eq
  rw [add_comm] at e
  exact Nat.ModEq.add_right_cancel' _ (eq.trans e.symm)

open BitRace.Marked.MontGuard

theorem no_exit (c : Bool) (j : ℕ) :
    let n := ones exponent
    let v := Marked.MontGuard.decode n ((2^16384)^limbs n.size 16384) (Marked.base [c])
    ¬ v^(2^j) ≡ 1 [MOD n] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD n] := by
  intro n v
  exact never_pm c (v:=v) (LengthGate.scaled_rep (odd_ones exponent_prime.pos) (Marked.base [c])
    16384 163840 (by rw [size_ones];decide)) j

theorem clock_example :
    limbs exponent 16384 = 10 ∧ CM.V exponent = 14840381830 ∧
    fiveCost 16384 10 2500 = 12289044040 := by
  have v : CM.V exponent = 14840381830 := by
    iterate 12 rw [CM.V_step (by decide)]
    rw [CM.V_small (by decide)]
    decide +kernel
  rw [v]
  decide +kernel

end BitRace.Replay.Composite.JetGate
