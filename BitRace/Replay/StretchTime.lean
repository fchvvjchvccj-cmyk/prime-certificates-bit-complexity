import BitRace.Replay.StretchRestore

/-! The narrow-to-wide prelude, exactly one batch, and restoration. The
comparison is charged by the batch itself, not once per coefficient. These
bounds leave the global primality test as a separate obligation. -/
namespace BitRace.PowerClass.Stretch

def batchCost (m N : ℕ) := (N+2)*(4*(m+1)*N+4)

def roundCost (u m J : ℕ) :=
  price u m J + batchCost m (J+(J+2)) + Trim.price m u (J+(J+2)) J

def nineteen (K J : ℕ) := roundCost (5*K+1) (19*(3*K+1)+K+2) J

theorem nineteen_eq (K J : ℕ) :
    nineteen K J = (928*K+354)*J^2+(3162*K+1218)*J+(2108*K+832) := by
  unfold nineteen roundCost batchCost price Trim.price
  ring

theorem nineteen_first : nineteen 16384 9 = 1732386324 := by decide +kernel

theorem nineteen_bound {K b J : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (fit : K*J ≤ b+K+1) :
    K * nineteen K J ≤ 1700*b^2 := by
  have len : 7*(K*J) ≤ 8*b := by omega
  have l2 : 49*(K*J)^2 ≤ 64*b^2 := by
    simpa only [mul_pow,show (7:ℕ)^2=49 by decide,show (8:ℕ)^2=64 by decide] using
      Nat.pow_le_pow_left len 2
  have s2 : 64*K^2 ≤ b^2 := by
    simpa only [mul_pow,show (8:ℕ)^2=64 by decide] using Nat.pow_le_pow_left hb 2
  have cross : 56*(K*(K*J)) ≤ 8*b^2 := by
    have p := Nat.mul_le_mul hb len
    calc
      _ = 8*K*(7*(K*J)) := by ring
      _ ≤ b*(8*b) := p
      _ = _ := by ring
  have r : nineteen K J ≤ 929*K*J^2+3163*K*J+2109*K := by
    rw [nineteen_eq]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : 928*K+354 ≤ 929*K))
      (Nat.mul_le_mul_right _ (by omega : 3162*K+1218 ≤ 3163*K))) (by omega)
  calc
    _ ≤ K*(929*K*J^2+3163*K*J+2109*K) := Nat.mul_le_mul_left _ r
    _ = 929*(K*J)^2+3163*(K*(K*J))+2109*K^2 := by ring
    _ ≤ _ := by omega

/-- Applicable to every number of batches chosen as a fixed machine parameter,
not to a number growing with the particular input bit length. -/
theorem allocation {K b r : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (limit : 25*1700*r ≤ 16*K) :
    r * nineteen K ((b+K+1)/K) ≤ 16*b^2/25 := by
  have t := nineteen_bound hk hb (Nat.mul_div_le (b+K+1) K)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (25:ℕ))]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
  calc
    _ = (25*r)*(K*nineteen K ((b+K+1)/K)) := by ring
    _ ≤ (25*r)*(1700*b^2) := Nat.mul_le_mul_left _ t
    _ = (25*1700*r)*b^2 := by ring
    _ ≤ (16*K)*b^2 := Nat.mul_le_mul_right _ limit
    _ = _ := by ring

theorem six_and_reserve {K b : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    6 * nineteen K ((b+K+1)/K) + (3*b^2)/200 ≤ 16*b^2/25 := by
  have t := nineteen_bound hk hb (Nat.mul_div_le (b+K+1) K)
  have l := Nat.mul_le_mul_right (nineteen K ((b+K+1)/K)) hk
  omega

end BitRace.PowerClass.Stretch
