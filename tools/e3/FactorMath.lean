import tools.e3.FactorReset

/-! 直接检查递推余数，不要求候选数预先为素数。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def width (b : ℕ) := 2*b.size+1
def rem (h d : ℕ) := ones d % (2*h+1)

theorem rem_bound (h d : ℕ) : rem h d ≤ 2*h := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem rem_step (h d : ℕ) : double h (rem h d) = rem h (d+1) := by
  have e : ones (d+1) = 2*ones d+1 := by
    unfold ones
    rw [pow_succ]
    have : 0 < (2:ℕ)^d := by positivity
    omega
  have m : rem h (d+1) = (2*rem h d+1)%(2*h+1) := by
    unfold rem
    rw [e]
    exact ((Nat.mod_modEq _ _).symm.mul_left 2).add_right 1
  rw [m]
  have := rem_bound h d
  unfold double
  split
  · rw [show 2*rem h d+1=2*rem h d-2*h+(2*h+1) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem room (le : k ≤ b.size+1) : 2*(k*b) < 2^width b := by
  have a : k ≤ 2^b.size := le.trans (Nat.lt_two_pow_self)
  have e : b < 2^b.size := Nat.size_le.mp le_rfl
  rw [width,pow_succ,two_mul b.size,pow_add,mul_comm _ 2]
  exact Nat.mul_lt_mul_of_pos_left
    ((Nat.mul_le_mul_right b a).trans_lt (Nat.mul_lt_mul_of_pos_left e (by positivity))) (by decide)

theorem length_room (b : ℕ) : b < 2^width b :=
  Nat.size_le.mp (by unfold width;omega)

def detects (b : ℕ) := 9 ≤ width b ∧ ∃ k, 1 ≤ k ∧ k ≤ b.size+1 ∧ 2*(k*b)+1 ∣ ones b

theorem proper (hb : 8 ≤ b) : 2*((b+1)*b)+1 < ones b := by
  unfold ones
  suffices g : 2*((b+1)*b)+2 < 2^b by omega
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b h ih => rw [pow_succ];nlinarith

theorem safe (hit : detects b) : ¬ (ones b).Prime := by
  obtain ⟨w,k,pos,le,div⟩ := hit
  have hb := Nat.lt_size.mp (show 3 < b.size by unfold width at w;omega)
  have a : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have small := (Nat.mul_le_mul_right b (show k ≤ b+1 by omega))
  have low := Nat.mul_le_mul_right b pos
  have := proper hb
  intro hp
  rcases (Nat.dvd_prime hp).mp div with h|h <;> omega

end BitRace.Replay.Composite.FactorGate
