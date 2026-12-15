import tools.e3.PowerOnes

/-! 全一模数下，任意二幂缩放都不能把小奇单位映成十二次单位根。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open BitRace.Marked.MontGuard
variable {x K : ℕ}

theorem reduce_power (b t : ℕ) : 2^t ≡ 2^(t%b) [MOD ones b] := by
  have h := ((period_ones b).pow (t/b)).mul_left (2^(t%b))
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h

theorem guard (hb : 1 < b) (hx : 1 < x) (odd : Odd x) (cp : x.Coprime (ones b))
    (small : x^12 < ones b) (K : ℕ) : Frame.reject K (ones b) x = false := by
  let N := ones b
  let E := K * limbs N.size K
  have pos : 0 < N := by unfold N;omega
  have unit := (Nat.coprime_two_left.mpr (odd_ones (by omega : 0 < b))).pow_left E
  have repx := represented (x:=x) pos unit
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [Frame.reject,decide_eq_true_eq,← pow_mul] at yes
  change (decode N (2^E) x)^12*x ≡ x [MOD N] at yes
  have e := Nat.ModEq.cancel_right_of_coprime cp.symm.gcd_eq_one
    (show (decode N (2^E) x)^12*x ≡ 1*x [MOD N] by rwa [one_mul])
  have power : x^12 ≡ 2^((E*12)%b) [MOD N] := by
    have h := repx.pow 12
    rw [mul_pow] at h
    have s := h.trans (e.mul_right ((2^E)^12))
    rw [one_mul,← pow_mul] at s
    exact s.trans (reduce_power _ _)
  let j := (E*12)%b
  have lt : 2^j < N := by
    have hj : j < b := Nat.mod_lt _ (by omega)
    have a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    rw [pow_succ] at a
    have d : 2^2 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
    unfold N ones
    omega
  have same : x^12 = 2^j := power.eq_of_lt_of_lt small lt
  generalize j = i at same
  cases i with
  | zero =>
    rw [pow_zero] at same
    exact (one_lt_pow₀ hx (by decide : 12 ≠ 0)).ne same.symm
  | succ j =>
    rw [pow_succ' 2 j] at same
    obtain ⟨u,h⟩ := (odd.pow : Odd (x^12))
    omega

theorem ample (hb : 131072 ≤ b) : 27^12 < ones b := by
  exact lt_of_lt_of_le (by decide : 27^12 < 2^60)
    (Nat.lt_size.mp (by rw [size_ones];omega : 60 < (ones b).size))

theorem both_markers (hb : 131072 ≤ b)
    (clean : ∀ x, 0 < x → x ≤ 27 → x.Coprime (ones b)) (K : ℕ) (c : Bool) :
    Frame.reject K (ones b) (Marked.base [c]) = false := by
  cases c with
  | false =>
    rw [show Marked.base [false] = 19 by decide +kernel]
    exact guard (by omega) (by decide) (by decide) (clean _ (by decide) (by decide))
      ((Nat.pow_le_pow_left (by decide : 19 ≤ 27) 12).trans_lt (ample hb)) K
  | true =>
    rw [show Marked.base [true] = 27 by decide +kernel]
    exact guard (by omega) (by decide) (by decide) (clean _ (by decide) (by decide)) (ample hb) K

end BitRace.Replay.Composite.ShapeTest.Power
