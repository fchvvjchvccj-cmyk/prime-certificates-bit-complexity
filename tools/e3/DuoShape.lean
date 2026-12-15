import tools.e3.FactorDeadline

/-! 由二是平方剩余，得到每四个候选中必须保留的两项。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def width (b : ℕ) := 2*b.size+3
def mode (b : ℕ) := lo (b/2)
def gap (m : Bool) : ℕ := if m then 3 else 1
def left (b h : ℕ) := 4*h-gap (mode b)*b
def right (h : ℕ) := 4*h
def pair (b k : ℕ) := 2*left b (k*b)+1 ∣ ones b ∨ 2*right (k*b)+1 ∣ ones b
def detects (b : ℕ) := 11 ≤ width b ∧ ∃ k, 1 ≤ k ∧ k ≤ b.size+3 ∧ pair b k

theorem low (b : ℕ) : 1 ≤ gap (mode b) ∧ gap (mode b) ≤ 3 := by
  unfold gap;split <;> decide

theorem fits (big : 1 < b) (le : k ≤ b.size+3) : 2*right (k*b) < 2^width b := by
  have aux (s : ℕ) (hs : 3 ≤ s) : s+3 ≤ 2^s := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ s h ih => rw [pow_succ];omega
  have e : b < 2^b.size := Nat.size_le.mp le_rfl
  rw [width,pow_add,two_mul b.size,pow_add,right]
  suffices h : k*b < 2^b.size*2^b.size by omega
  by_cases hs : 3 ≤ b.size
  · exact ((Nat.mul_le_mul_right b (le.trans (aux _ hs))).trans_lt
      (Nat.mul_lt_mul_of_pos_left e (by positivity)))
  · have a := Nat.mul_le_mul_right b le
    generalize b.size = s at *
    interval_cases s <;> norm_num at * <;> omega

theorem length_room (b : ℕ) : b < 2^width b :=
  Nat.size_le.mp (by unfold width;omega)

theorem large_enough (h : 11 ≤ b) : 8*((b+3)*b)+1 < ones b := by
  unfold ones
  suffices g : 8*((b+3)*b)+2 < 2^b by omega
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
  have small := Nat.mul_le_mul_right b (show k ≤ b+3 by omega)
  have lb := Nat.mul_le_mul_right b pos
  have ub := Nat.mul_le_mul_right b (low b).2
  have := large_enough big
  intro pr
  unfold pair left right at dv
  rcases dv with dv|dv <;> rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

theorem mod_eight {p : ℕ} (hp : p.Prime) (odd : Odd b) (div : p ∣ ones b) :
    p%8=1 ∨ p%8=7 := by
  let : Fact p.Prime := ⟨hp⟩
  have cp := Nat.Coprime.of_dvd_right div (Nat.coprime_two_left.mpr (odd_ones odd.pos))
  have ne : p ≠ 2 := by have := Nat.odd_iff.mp (Nat.coprime_two_left.mp cp);omega
  apply (ZMod.exists_sq_eq_two_iff ne).mp
  have e := (period_ones b).of_dvd div
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at e
  refine ⟨2^((b+1)/2),?_⟩
  have := Nat.odd_iff.mp odd
  rw [← pow_add,show (b+1)/2+(b+1)/2=b+1 by omega,pow_succ,e,one_mul]

theorem eligible (odd : Odd b) (e : (2*(i*b)+1)%8=1 ∨ (2*(i*b)+1)%8=7) :
    i%4 = 0 ∨ i%4 + gap (mode b) = 4 := by
  have tg : i*b%4=0 ∨ i*b%4=3 := by omega
  rw [Nat.mul_mod] at tg
  have := Nat.odd_iff.mp odd
  unfold gap mode lo
  have h : b%4=1 ∨ b%4=3 := by omega
  rcases h with h|h <;> rw [h] at tg <;> split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega

end BitRace.Replay.Composite.DuoGate
