import BitRace.Replay.StretchRecognize
import BitRace.Replay.StretchNorm

/-! Real unbounded input families, without advice on where a nonzero block
appears. The head and the last coefficient need not be consecutive blocks. -/
namespace BitRace.PowerClass.Stretch.Nineteen

variable {K J a c : ℕ}

theorem stripped (K J n : ℕ) :
    marked K (J+1) (2^K*n) = 2^K * marked K J n := by
  rw [marked,bit,Nat.mul_mod_right,ite_eq_right (by decide),Nat.zero_add,
    Nat.mul_div_cancel_left n (by positivity)]

theorem silent (small : a < 2^K) (neq : a ≠ 152) (j J : ℕ) :
    marked K J ((2^K)^j*a) = 0 := by
  induction j generalizing J with
  | zero =>
    cases J with
    | zero => rfl
    | succ J =>
      have charge := marked_bound K J 0
      rw [pow_zero,one_mul,marked,bit,Nat.mod_eq_of_lt small,ite_eq_right neq,Nat.div_eq_of_lt small,
        show marked K J 0=0 by omega,Nat.mul_zero]
  | succ j ih =>
    cases J with
    | zero => rfl
    | succ J => rw [pow_succ',mul_assoc,stripped,ih,Nat.mul_zero]

theorem middle (small : a < 2^K) (neq : a ≠ 152) (radix : 152 < 2^K)
    (k j : ℕ) (space : j < J) :
    marked K J ((2^K)^j*(152+(2^K)^(k+1)*a)) = (2^K)^j := by
  induction j generalizing J with
  | zero =>
    cases J with
    | zero => omega
    | succ J =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc,marked,bit,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt radix,ite_eq_left rfl,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt radix,Nat.zero_add,silent small neq,Nat.mul_zero,Nat.add_zero]
  | succ j ih =>
    cases J with
    | zero => omega
    | succ J =>
      rw [pow_succ' _ j,mul_assoc,stripped,ih (by omega)]

theorem selected (small : a < 2^K) (neq : a ≠ 152) (radix : 152 < 2^K)
    (lowBlock : c < 2^K) (j : ℕ) (space : j+1 < J) :
    extract K J (c + 152*(2^K)^(j+1) + a*((2^K)^(j+1))^2) = (2^K)^(j+1) := by
  have rearrange : c + 152*(2^K)^(j+1) + a*((2^K)^(j+1))^2 =
      c + 2^K*((2^K)^j*(152+(2^K)^(j+1)*a)) := by rw [pow_succ'];ring
  rw [extract,rearrange,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lowBlock,
    Nat.zero_add,middle small neq radix _ _ (by omega),pow_succ']

theorem norm_selected (radix : 1444 < 2^K) (j : ℕ)
    (fit : norm ((2^K)^(j+1)) < (2^K)^J) :
    extract K J (norm ((2^K)^(j+1))) = (2^K)^(j+1) := by
  have expr (D : ℕ) : norm D = 23+152*D+1444*D^2 := by unfold norm root; ring
  have space : j+1 < J := by
    by_contra! h
    have z := Nat.pow_le_pow_right (by omega : 1 ≤ 2^K) h
    rw [expr] at fit
    omega
  rw [expr]
  exact selected radix (by decide) (by omega) (by omega) j space

theorem armed {x : ℕ} (radix : 1444 < 2^K) (j : ℕ)
    (fit : norm ((2^K)^(j+1)) < (2^K)^J) (i : Slot) :
    let n := norm ((2^K)^(j+1))
    let D := extract K J n
    activate (build (feeder K) beginState J n x).1 = true ∧
      ∀ k, cyclic (left D) (right D) k % n = cyclic (left D) (right D) i % n := by
  dsimp only
  rw [active_iff fit,criterion,norm_selected radix j fit]
  have res (D : ℕ) : norm D % 19 = 4 := by
    rw [show norm D = 4 + 19*(1+8*D+76*D^2) by unfold norm root;ring,
      Nat.add_mul_mod_self_left]
  exact ⟨⟨by positivity,res _⟩,dvd_refl _⟩

end BitRace.PowerClass.Stretch.Nineteen
