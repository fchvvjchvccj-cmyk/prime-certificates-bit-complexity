import BitRace.Replay.StretchDirectGate

/-! Charge each actual bit of the two constant keys instead of bounding
all of them by the worst mixed Montgomery instruction. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Fork
variable {K J n : ℕ}

theorem prices (K J : ℕ) :
    Seek.cost K J small=18+(12*J+26)*Mont.cycle K J ∧
    Seek.cost K J large=30+(19*J+42)*Mont.cycle K J := by
  constructor <;>
    simp [Seek.cost,small,large,Pulse.fee,Pulse.ticks] <;> ring

def tariff (K J : ℕ) := 48+(39*J+71)*Mont.cycle K J

theorem branch [NeZero n] (h : n%2^K=1) :
    Fast.bill K J n =
      if Fast.need (n : ZMod 11) (Fast.observed K J n) then tariff K J
      else 18+(20*J+29)*Mont.cycle K J := by
  rw [Fast.bill,ite_eq_left h,Fast.work,Fast.afterSmall,Probe.cost,
    (prices K J).1,(prices K J).2]
  unfold tariff
  split <;> ring

theorem upper [NeZero n] (K J : ℕ) : Fast.bill K J n ≤ tariff K J := by
  by_cases h : n%2^K=1
  · rw [branch h]
    split
    · exact le_rfl
    · unfold tariff
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by omega))
  · rw [Fast.one_pass h]
    have pos : 1≤39*J+71 := by omega
    unfold tariff
    have g := Nat.mul_le_mul_right (Mont.cycle K J) pos
    omega

theorem single (K J : ℕ) : tariff K J ≤ nineteen K J := by
  rw [nineteen_eq]
  unfold tariff Mont.cycle
  have h : 48+(39*J+71)*((20*K+8)*J+4) +
      ((148*K+42)*J^2+(1742*K+494)*J+(2108*K+500)) =
      (928*K+354)*J^2+(3162*K+1218)*J+(2108*K+832) := by ring
  exact Nat.le.intro h

end BitRace.PowerClass.Stretch.Sparse.Descend.Door
