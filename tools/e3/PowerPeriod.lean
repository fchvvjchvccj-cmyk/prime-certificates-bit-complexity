import tools.e3.PowerLimit

/-! 只用模同余认证周期。无需假设见证因子为素数，也不将其输入机器。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def residue (x m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s+1, j =>
    let y := residue x m s (j/2)
    (y*y*(if j%2=0 then 1 else x))%m

theorem residue_ok (x m s j : ℕ) (room : j < 2^s) :
    residue x m s j ≡ x^j [MOD m] := by
  induction s generalizing j with
  | zero =>
    have : j=0 := by rw [pow_zero] at room;omega
    rw [this,residue,pow_zero]
  | succ s ih =>
    rw [pow_succ] at room
    have prev := ih (j/2) (by omega)
    rw [residue]
    apply (Nat.mod_modEq ..).trans
    apply ((prev.mul prev).mul_right _).trans
    rw [← pow_add]
    split
    · rw [mul_one,show j/2+j/2=j by omega]
    · rw [← pow_succ,show j/2+j/2+1=j by omega]

abbrev witness := 2550183799

theorem raw_order (c : Bool) :
    let x := Marked.base [c]
    ¬ x^206 ≡ 1 [MOD witness] ∧ (x^206)^1275091899 ≡ 1 [MOD witness] := by
  intro x
  have hx : residue x witness 38 (206*1275091899) = 1 := by
    unfold x
    cases c <;> decide +kernel
  have h := residue_ok x witness 38 (206*1275091899) (by decide)
  rw [hx,pow_mul] at h
  exact ⟨by unfold x;cases c <;> decide +kernel,h.symm⟩

theorem odd_period {x p : ℕ} (off : ¬ x ≡ 1 [MOD witness]) (period : x^p ≡ 1 [MOD witness])
    (odd : Nat.Coprime 2 p) (i : ℕ) : ¬ x^(2^i) ≡ 1 [MOD witness] := by
  have ord (j : ℕ) : orderOf (x : ZMod witness) ∣ j ↔ x^j ≡ 1 [MOD witness] := by
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  intro h
  have div := Nat.dvd_gcd ((ord _).mpr h) ((ord p).mpr period)
  rw [(odd.pow_left i).gcd_eq_one] at div
  exact off (by simpa only [pow_one] using (ord 1).mp div)

theorem never_one (c : Bool) (i : ℕ) :
    ¬ (Marked.base [c] ^ 206)^(2^i) ≡ 1 [MOD witness] :=
  odd_period (raw_order c).1 (raw_order c).2 (by decide) i

theorem persists (hb : 103 ∣ b) (c : Bool) {v E : ℕ}
    (represents : Marked.base [c] ≡ v*2^E [MOD ones b]) (j : ℕ) :
    ¬ v^(2^j) ≡ 1 [MOD ones b] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD ones b] := by
  have div := (show witness ∣ 2^103-1 by decide +kernel).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 hb)
  have two : (2^E)^206 ≡ 1 [MOD witness] := by
    rw [← pow_mul,mul_comm,pow_mul]
    simpa using (show 2^206 ≡ 1 [MOD witness] by decide +kernel).pow E
  have a := (represents.of_dvd div).pow 206
  rw [mul_pow] at a
  have h : Marked.base [c] ^ 206 ≡ v^206 [MOD witness] := by
    simpa using a.trans (two.mul_left (v^206))
  have bad (i : ℕ) (e : v^(2^i) ≡ 1 [MOD ones b]) : False := by
    apply never_one c i
    apply (h.pow _).trans
    rw [← pow_mul,mul_comm,pow_mul]
    simpa using (e.of_dvd div).pow 206
  refine ⟨bad j,fun e => bad (j+1) ?_⟩
  rw [pow_succ,pow_mul,sq]
  have eq := e.mul_left (v^(2^j))
  rw [mul_add,mul_one,mul_zero] at eq
  rw [add_comm] at e
  exact Nat.ModEq.add_right_cancel' _ (eq.trans e.symm)

end BitRace.Replay.Composite.ShapeTest.Power
