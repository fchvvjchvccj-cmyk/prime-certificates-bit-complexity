import BitRace.EF.Criterion.Hexagon
import BitRace.EF.Criterion.SingleMultiplicity

/-! 用精确的整数公式给出循环阶和实际平移个数，所有小余量均由位长吸收。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair UniformPair.Single Hexagon

def limit (b : ℕ) := (b+10)^2/12
def shifts (b t : ℕ) := scale b t + t.size

variable {b t r : ℕ}

theorem shifts_mono (b : ℕ) (h : t ≤ r) : shifts b t ≤ shifts b r := by
  have hs := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 3 h)
  have hh := Nat.mul_le_mul_left (b+1) (Nat.succ_le_succ hs)
  simp only [Nat.succ_eq_add_one] at hh
  have ht := Nat.size_le_size h
  unfold shifts scale
  omega

theorem log_room (ht : 27 ≤ t) : t.size ≤ (3*t).sqrt := by
  have aux (k : ℕ) (hk : 6 ≤ k) : (k+1)^2 ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ 2]; nlinarith
  apply Nat.size_le.mpr
  exact lt_of_lt_of_le ((lt_of_le_of_lt (by omega : t ≤ 3*t)
    (Nat.lt_succ_sqrt (3*t)))) (by
      rw [← sq]
      exact aux _ (Nat.le_sqrt.mpr (by omega)))

theorem room (hb : 8 ≤ b) (ht : limit b < t) : 4 ≤ shifts b t ∧ shifts b t < t := by
  let z := (3*t).sqrt
  have h₁ : 27 ≤ t := by unfold limit at ht; have := Nat.pow_le_pow_left (by omega : 18 ≤ b+10) 2; omega
  have h₂ : 4 ≤ t.size := Nat.lt_size.mpr (by omega)
  have h₃ : (b+10)^2 < 12*t := by unfold limit at ht; omega
  have h₄ : 3*t < (z+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h₅ : b+1+8 ≤ 2*z := by
    have h₆ : (b+10)^2 < (2*(z+1))^2 := by nlinarith only [h₃,h₄]
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h₆
    omega
  have h₇ : z*z ≤ 3*t := Nat.sqrt_le _
  have h₈ : (b+1)*(z+1)+6+6*t.size < 6*t := by
    have hl : t.size ≤ z := log_room h₁
    nlinarith only [Nat.mul_le_mul_right (z+1) h₅,h₇,hl]
  change 4 ≤ (b+1)*(z+1)/6+1+t.size ∧ (b+1)*(z+1)/6+1+t.size < t
  omega

theorem plentiful (hb : 8 ≤ b) (ht : limit b < t) :
    2^(2*scale b t) < Fintype.card (Choice (shifts b t)) := by
  obtain ⟨hm,hi⟩ := room hb ht
  rw [card_choice]
  apply Nat.lt_of_mul_lt_mul_left (a := shifts b t)
  apply lt_of_le_of_lt _ (Nat.four_pow_lt_mul_centralBinom _ hm)
  have hh := hi.trans (Nat.lt_size_self t)
  apply (Nat.mul_le_mul_right _ hh.le).trans
  rw [← pow_add,show 4 = (2:ℕ)^2 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold shifts; omega)

end BitRace.EF.Criterion.Single
