import tools.e3.JetTest

/-! 双轨并行时的全域费用界。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (left right mode gap rows row_length stack_length xval yval saved count_eq countTime prepared Load loader pair hit low locate)
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def bound (b : ℕ) := LengthGate.bound b + (33*b+14*b.size+23) +
  rounds b*block b + b + (7*width b+2)

theorem affordable (h : invoice b t) : 2*b+t+3 ≤ bound b := by
  obtain ⟨y,i,j,ok,le,e⟩ := h
  have := LengthGate.affordable ok.1 le
  unfold bound
  split at e
  · omega
  · obtain ⟨k,good,rfl⟩ := e
    have a := Nat.mul_le_mul_right (block b) good.2.1
    have := count_eq b
    rw [price,spend,Nat.sub_zero]
    split <;> omega


theorem less_rounds (hb : 131072 ≤ b) :
    rounds b*block b < (b.size+3)*DuoGate.block b := by
  have sm : 4*b.size+9 < b := by
    have aux (i : ℕ) (hi : 17 ≤ i) : 4*(i+1)+9 < 2^i := by
      induction i,hi using Nat.le_induction with
      | base => decide
      | succ i hi ih => rw [pow_succ];omega
    have lo := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
    have a := aux (b.size-1) (by omega)
    have := Nat.lt_size.mp (show b.size-1 < b.size by omega)
    omega
  have v : rounds b ≤ 2*b.size+5 := by unfold rounds;split <;> omega
  have a := Nat.mul_le_mul_right ((b+1)/2+1) v
  have t : rounds b*((b+1)/2+1) < (b.size+3)*(b+1) := by
    have := Nat.mul_le_mul_left (2*b.size+5) (show 2*((b+1)/2+1) ≤ b+3 by omega)
    nlinarith
  rw [block,DuoGate.block,← mul_assoc,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right t (by unfold cost;omega)

theorem improves_time (hb : 131072 ≤ b) : bound b < DuoGate.bound b := by
  have := less_rounds hb
  unfold bound DuoGate.bound
  change LengthGate.bound b + (33*b+14*b.size+23) + rounds b*block b + b + (7*width b+2) <
    LengthGate.bound b + (33*b+14*b.size+23) + (b.size+3)*DuoGate.block b + b + (7*width b+2)
  omega

theorem full_price (hb : 131072 ≤ b) : price b (rounds b) < DuoGate.price b (b.size+3) := by
  rw [price,spend,DuoGate.full_price]
  simp only [last,le_refl,decide_true,ite_true,Nat.sub_zero]
  have := less_rounds hb
  unfold width DuoGate.width
  omega

theorem limit (h : 131072 ≤ b) : 4*bound b ≤ b^2 :=
  (Nat.mul_le_mul_left 4 (improves_time h).le).trans (DuoGate.limit h)
theorem fine (h : 16777216 ≤ b) : 300*bound b ≤ b^2 :=
  (Nat.mul_le_mul_left 300 (improves_time (by omega : 131072 ≤ b)).le).trans (DuoGate.fine h)

theorem large_enough (h : 13 ≤ b) : 8*((2*b+5)*b)+1 < ones b := by
  unfold ones
  suffices g : 8*((2*b+5)*b)+2 < 2^b by omega
  induction b, h using Nat.le_induction with
  | base => decide
  | succ b h ih => rw [pow_succ];nlinarith

theorem safe (hp : b.Prime) (hit : detects b) : ¬ (ones b).Prime := by
  obtain ⟨w,k,pos,le,dv⟩ := hit
  have hb := Nat.lt_size.mp (show 3 < b.size by unfold width at w;omega)
  have big : 11 ≤ b := by
    by_contra! h
    change 8 ≤ b at hb
    interval_cases b <;> revert hp <;> decide
  have a : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have small := Nat.mul_le_mul_right b (show k ≤ 2*b.size+5 by unfold rounds at le;split at le <;> omega)
  have lb := Nat.mul_le_mul_right b pos
  have ub := Nat.mul_le_mul_right b (low b).2
  have lim : 8*((2*b.size+5)*b)+1 < ones b := by
    by_cases e : 13 ≤ b
    · exact lt_of_le_of_lt (by gcongr) (large_enough e)
    interval_cases b <;> decide
  have := lim
  intro pr
  unfold pair left right at dv
  rcases dv with dv|dv <;> rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

end BitRace.Replay.Composite.JetGate
