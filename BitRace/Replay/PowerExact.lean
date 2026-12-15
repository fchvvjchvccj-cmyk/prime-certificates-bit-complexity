import BitRace.Replay.PowerGraph

/-! Exponential form of the density inequality. Use the actual
bit length of the combined modulus, even when larger than n. -/
namespace BitRace.PowerClass.Lower
open Sign
variable {n h e b a : ℕ}

theorem cleanup (lo : 72 ≤ a) (bs : 4*b.size ≤ a) (fit : h.size ≤ (a+1)*b) :
    12*a*h.size ≤ 2^a := by
  have small : b ≤ 2^(a/2) := (Nat.lt_size_self b).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have bound := Nat.mul_le_mul (growth lo) small
  rw [← pow_add] at bound
  refine le_trans ?_ (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have t : 12*a*(a+1) ≤ 24*a^2 := by nlinarith
  exact (Nat.mul_le_mul_left (12*a) fit).trans
    (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ t)

theorem bit_limit (ok : Covers n h e) (pos : 0 < e)
    (large : n.size ≤ 4*h.size) (hb : 131072 ≤ n.size)
    (small : 20*n.size.size*e ≤ n.size) :
    let a := (h.size-1)/e
    2^(a-(a.size+4)) < period n h := by
  let z := (h.size-1)/e
  have bs := (Focus.Sample.logarithm hb).1
  have lo : 4*n.size.size ≤ z := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have step : 4*n.size.size*e+1 ≤ h.size := by nlinarith
    omega
  have fit : h.size ≤ (z+1)*n.size := by
    have d := Nat.mod_add_div (h.size-1) e
    have rem := Nat.mod_lt (h.size-1) pos
    have cap : h.size ≤ (z+1)*e := by
      unfold z
      rw [add_mul,mul_comm _ e,one_mul]
      omega
    exact cap.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have powers : z*e < h.size := by
    have hi := Nat.div_mul_le_self (h.size-1) e
    have live : 0 < h.size := Nat.lt_size.mpr (by have := ok.1;omega)
    unfold z
    omega
  have hi : 72 ≤ z := by omega
  have many := count ok pos (by omega : 32 ≤ z) powers
  have cleared := cleanup hi lo fit
  have waste : 2^z < 12*z*period n h := by nlinarith
  have step (j : ℕ) (start : 72 ≤ j) : j < 2^(j-4) := by
    induction j,start using Nat.le_induction with
    | base => decide
    | succ i he ih =>
      rw [show i+1-4=i-4+1 by omega,pow_succ]
      omega
  have lim := Nat.size_le.mpr (step z hi)
  have short : 12*z ≤ 2^(z.size+4) := by
    rw [pow_add]
    have := Nat.lt_size_self z
    omega
  have bound := waste.trans_le (Nat.mul_le_mul_right _ short)
  change 2^(z-(z.size+4)) < period n h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(z.size+4)))
  rwa [← pow_add,Nat.add_sub_of_le (by omega)]

theorem sign_bits (ok : Covers n h 2) (job : End n h) (hb : 131072 ≤ n.size) :
    let a := (h.size-1)/2
    2^(a-(a.size+4)) < period n h := by
  have v := Focus.Sample.logarithm hb
  have sq : 2 ≤ n.size.size^2 := by nlinarith [v.1]
  have prod := Nat.mul_le_mul_left n.size.size sq
  apply bit_limit ok (by decide) (end_large ok.1 job) hb
  nlinarith [v.2]

end BitRace.PowerClass.Lower
