import BitRace.Replay.StretchTrace

/-! A descent batch is useful for partial geometric hits as well as
for failed global tests. The total number of batches is charged to
the ordinary padded column count, not to the value of the modulus. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

def reduced (K : ℕ) (a b : Duo) : Prop :=
  ∃ lo hi, Stage a lo hi b K


theorem initial_bound {a : Duo} {K J : ℕ} (h : height a < (2:ℤ)^(K*J)) :
    area a < (2:ℤ)^(2*(K*J)) := by
  have hx := (max_lt_iff.mp h).1
  have hy := (max_lt_iff.mp h).2
  rw [two_mul,pow_add]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx.le hy (abs_nonneg _) (by positivity)

inductive Chain (K : ℕ) (a : Duo) : ℕ → Duo → Prop
  | nil : Chain K a 0 a
  | snoc {j : ℕ} {b c : Duo} : Chain K a j b → reduced K b c → Chain K a (j+1) c

variable {a b : Duo} {K J j : ℕ}

theorem chain_bound (h : Chain K a j b) :
    content b=content a ∧ height b≤height a ∧
    3^(K*j)*area b ≤ 2^(K*j)*area a := by
  induction h with
  | nil => simp
  | @snoc j b c _hr hr ih =>
    obtain ⟨lo,hi,hs⟩ := hr
    refine ⟨hs.gcd.trans ih.1,hs.top.trans ih.2.1,?_⟩
    rw [Nat.mul_succ,pow_add,pow_add,mul_assoc,mul_assoc]
    calc
      _ ≤ 3^(K*j)*(2^K*area b) := mul_le_mul_of_nonneg_left hs.shrink (by positivity)
      _ = 2^K*(3^(K*j)*area b) := mul_left_comm _ _ _
      _ ≤ 2^K*(2^(K*j)*area a) := mul_le_mul_of_nonneg_left ih.2.2 (by positivity)
      _ = _ := mul_left_comm _ _ _

theorem terminal (h : Chain K a (4*J) b) (size : height a < (2:ℤ)^(K*J)) :
    area b=0 := by
  have price := (chain_bound h).2.2
  have num := initial_bound size
  rw [show K*(4*J)=4*(K*J) by ring,pow_mul (3:ℤ) 4,pow_mul (2:ℤ) 4] at price
  rw [pow_mul] at num
  have step : ((2:ℤ)^4)^(K*J) * ((2:ℤ)^2)^(K*J) ≤ ((3:ℤ)^4)^(K*J) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by decide) (by decide) _
  have lt := (mul_lt_mul_of_pos_left num (show (0:ℤ)<(2^4)^(K*J) by positivity)).trans_le step
  have nonneg : 0 ≤ area b := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  by_contra ne
  have pos : (1:ℤ)≤area b := by omega
  have hl : ((3:ℤ)^4)^(K*J) ≤ (3^4)^(K*J)*area b :=
    le_mul_of_one_le_right (by positivity) pos
  exact not_lt.mpr (hl.trans price) lt

theorem final_value (h : Chain K a (4*J) b) (size : height a < (2:ℤ)^(K*J)) :
    height b=(content a : ℤ) := by
  have zero := terminal h size
  rw [← (chain_bound h).1]
  unfold area at zero
  rcases mul_eq_zero.mp zero with hx|hy
  · simp [height,content,abs_eq_zero.mp hx]
  · simp [height,content,abs_eq_zero.mp hy]

end BitRace.PowerClass.Stretch.Sparse.Descend
