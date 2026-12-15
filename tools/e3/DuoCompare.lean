import tools.e3.DuoReduced

/-! 对同一位长比较走满所有候选的真实费用。未把两张表的不同最坏输入相加。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem full_price (b : ℕ) :
    price b (b.size+3) = countTime b+23 + ((b.size+3)*block b + b + (7*width b+2)) := by
  simp [price,spend,last]

theorem previous_price (b : ℕ) :
    FactorGate.price b (b.size+1) = FactorGate.countTime b+8 +
      ((b.size+1)*FactorGate.block b+b+(6*FactorGate.width b+2)) := by
  simp [FactorGate.price,FactorGate.spend,FactorGate.last]

theorem block_budget (hb : 131072 ≤ b) :
    5*((b.size+3)*block b) ≤ 7*((b.size+1)*FactorGate.block b) := by
  have low := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have eq : 5*((b.size+3)*(56*b.size+88)) ≤ 7*((b.size+1)*(48*b.size+28)) := by
    nlinarith
  unfold block FactorGate.block width FactorGate.width cost
  nlinarith [Nat.mul_le_mul_left (b+1) eq]

theorem full_budget (hb : 131072 ≤ b) :
    5*price b (b.size+3) ≤ 7*FactorGate.price b (b.size+1) := by
  rw [full_price,previous_price]
  have a := count_eq b
  have c := FactorGate.count_eq b
  have d := block_budget hb
  have s : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have l := List.count_le_length (a:=true) (l:=b.bits)
  rw [Nat.size_eq_bits_len] at l
  unfold width FactorGate.width
  omega

theorem old_hit : detects FactorGate.exponent := by
  refine ⟨by decide,5,by decide,by decide,Or.inr ?_⟩
  rw [show 2*right (5*FactorGate.exponent)+1=FactorGate.modulus by decide]
  exact FactorGate.counter.1

theorem fifth (ok : Finish FactorGate.exponent j) : j=5 := by
  have atFive : hit FactorGate.exponent 5=true := by
    rw [hit,decide_eq_true_eq]
    refine ⟨by decide,Or.inr ?_⟩
    rw [show 2*right (5*FactorGate.exponent)+1=FactorGate.modulus by decide]
    exact FactorGate.counter.1
  have le : j ≤ 5 := by
    by_contra! bad
    rw [ok.2.2.2 5 (by decide) bad] at atFive
    contradiction
  have a := (finish_iff ok).mpr old_hit
  rw [hit,decide_eq_true_eq] at a
  have lt := ok.1
  by_contra! bad
  have no (x : ℕ) (gt : 1 < x) (small : x < FactorGate.modulus)
      (dv : x ∣ ones FactorGate.exponent) : False := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd gt.ne'
    have bound := FactorGate.sharp.2.2 p hp (h.trans dv)
    exact small.not_ge (bound.trans (Nat.le_of_dvd (by omega) h))
  have lo := Nat.mul_le_mul_right FactorGate.exponent lt
  have hi := Nat.mul_le_mul_right FactorGate.exponent (show j ≤ 4 by omega)
  have z := Nat.mul_le_mul_right FactorGate.exponent (low FactorGate.exponent).2
  rcases a.2 with h|h <;> apply no _ _ _ h <;> simp only [FactorGate.modulus,FactorGate.exponent,left,right] at * <;> omega

end BitRace.Replay.Composite.DuoGate
