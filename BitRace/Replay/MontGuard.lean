import BitRace.EF.Criterion.Chain
import BitRace.EF.Criterion.Witness

/-! A raw Montgomery word represents x/R. To test whether its twelfth
power is 1, compare the thirteenth-power output with the raw word.
One may reject extra nonunits on composites. -/
namespace BitRace.Marked.MontGuard
open EF.Criterion EF.Criterion.Mont

variable {n p x a R t K N b : ℕ}

/-- This natural number is a mathematical interpretation of the frame.
The circuit need not compute a modular inverse. -/
def decode (n R x : ℕ) : ℕ := ((x : ZMod n)*(R : ZMod n)⁻¹).val

theorem represented (hn : 0 < n) (hu : R.Coprime n) :
    x ≡ decode n R x * R [MOD n] := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, decode, ZMod.natCast_zmod_val,
    mul_assoc, mul_comm (_ : ZMod n)⁻¹, ZMod.coe_mul_inv_eq_one R hu, mul_one]

theorem output_eq (input : x ≡ a*R [MOD n]) (out : t ≡ a^13*R [MOD n]) :
    t ≡ a^12*x [MOD n] := by
  apply out.trans
  rw [show a^13*R = a^12*(a*R) by ring]
  exact (input.mul_left _).symm

theorem compare_iff (hx : x < n) (ht : t < 2*n) :
    t ≡ x [MOD n] ↔ t = x ∨ t = x+n := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx]
  by_cases l : t < n
  · rw [Nat.mod_eq_of_lt l]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show t-n<n by omega)]
    omega

theorem blocks (hx : x < n) (ht : t < 2*n)
    (input : x ≡ a*R [MOD n]) (out : t ≡ a^13*R [MOD n])
    (bad : orderOf (a : ZMod n) ∣ 12) : t = x ∨ t = x+n := by
  apply (compare_iff hx ht).mp
  apply (output_eq input out).trans
  have h := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp bad)
  simpa only [one_mul] using h.mul_right x

theorem accurate (hp : p.Prime) (pos : 0 < x) (hx : x < p) (ht : t < 2*p)
    (input : x ≡ a*R [MOD p]) (out : t ≡ a^13*R [MOD p]) :
    t = x ∨ t = x+p ↔ orderOf (a : ZMod p) ∣ 12 := by
  refine ⟨fun h => ?_, blocks hx ht input out⟩
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos hx)
  have eq := (output_eq input out).symm.trans ((compare_iff hx ht).mpr h)
  rw [orderOf_dvd_iff_pow_eq_one, power_one_iff]
  apply Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
  simpa only [one_mul] using eq

theorem calls_thirteen : Binary.calls 13 = 5 := by decide +kernel

/-- Enough room for this fixed exponent. N is the least whole number
of K-bit limbs that accommodates the two extra input bits. -/
def limbs (b K : ℕ) := (b + K + 1) / K

theorem layout (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    8 ≤ limbs b K ∧ b+2 ≤ K*limbs b K ∧ 4*(K*limbs b K) ≤ 5*b := by
  have kp : 0 < K := by omega
  have low : 8 ≤ limbs b K := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have h := Nat.mod_add_div (b+K+1) K
  have lt := Nat.mod_lt (b+K+1) kp
  unfold limbs at *
  omega

theorem fits (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) : 4*n ≤ (2^K)^limbs n.size K := by
  rw [← pow_mul]
  have room := (layout hk hb).2.1
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) room)
  rw [pow_add]
  have := Nat.lt_size_self n
  omega

theorem action_bound (hk : 16384 ≤ K) (hn : 8 ≤ N) :
    clock K N (Binary.calls 13) ≤ 121 * K * N^2 := by
  rw [calls_thirteen,clock,action_eq]
  have h1 : 8*N ≤ N^2 := by nlinarith
  have h2 : 16384*N ≤ K*N := Nat.mul_le_mul_right _ hk
  have h3 : 16384*N^2 ≤ K*N^2 := Nat.mul_le_mul_right _ hk
  have h4 : K*(8*N) ≤ K*N^2 := Nat.mul_le_mul_left K h1
  nlinarith

theorem small_share (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    64 * clock K (limbs b K) (Binary.calls 13) ≤ b^2 := by
  obtain ⟨hn,_,up⟩ := layout hk hb
  have h := Nat.pow_le_pow_left up 2
  rw [mul_pow,mul_pow 5,mul_pow K] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
  have had := Nat.mul_le_mul_left K (action_bound hk hn)
  have more := Nat.mul_le_mul_right (b^2) hk
  nlinarith only [h,had,more,Nat.zero_le (b^2)]

open EF.Criterion.Sweep EF.Criterion.MulDigit Replay

/-- One concrete pass of the collaborator's circuit, with the raw word x
already resident in the two indicated slots. The outgoing comparison and
the cost of constructing both frames are separate from this clock. -/
theorem run {y : ℕ} {S : Type} {P : S → Cmd S}
    {e : Lane K ≃ Column (width K)} {d : Ext K} {p : Ports K S}
    {u a b : Bits} {tree : Tree} (h : Circuit P e d p)
    (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (ho : Odd n) (hx : x < n)
    (r : ∀ y' t, t < 2*n →
      t ≡ (decode n ((2^K)^limbs n.size K) x)^12*x [MOD n] →
      Runs P p.exit u (stack (sheet e d (limbs n.size K) 0 y' n t 0 x) a) b tree) :
    Runs P p.fetch u (stack (sheet e d (limbs n.size K) 0 y n x 0 x) a)
      (tape (ops 13) b) (timed (clock K (limbs n.size K) 5) tree) ∧
    64 * clock K (limbs n.size K) 5 ≤ n.size^2 := by
  rw [← calls_thirteen]
  refine ⟨?_,small_share hk hb⟩
  have enc := represented (x := x) (show 0 < n by omega)
    (((Nat.coprime_two_right.mpr ho).pow_right K).pow_right (limbs n.size K)).symm
  have hn := (layout hk hb).1
  apply Mont.power (v := 13) h (by omega) ho (fits hk hb) (by decide) (by omega) enc
  intro y' t ht out
  exact r y' t ht (output_eq enc out)

end BitRace.Marked.MontGuard
