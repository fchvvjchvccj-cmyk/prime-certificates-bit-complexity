import tools.e3.FactorFrozen

/-! 分开证明大位长拒绝界与更大位长的重试界。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

open LengthGate (packed_bound)

def overhead (K b t : ℕ) := t+9+Coin.base K b

theorem short_room (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (s : schedule n j) :
    overhead K n.size j < CM.V n.size := by
  have := packed_bound hk hb
  have := schedule_limit (by omega) s
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  unfold overhead
  omega

theorem rich (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (s : schedule n j)
    (big : 16777216 ≤ n.size ∨ n ≠ ones n.size) :
    2*overhead K n.size j + Coin.cap n.size < CM.V n.size := by
  have a := packed_bound hk hb
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have f : 300*(j+3) ≤ n.size^2 := by
    unfold schedule at s
    split at s
    · obtain ⟨_,ok,rfl⟩ := s
      exact (Nat.mul_le_mul_left 300 (affordable ok)).trans (fine (by tauto))
    · obtain ⟨_,_,le,rfl⟩ := s
      have := Ternary.full_budget (by omega) le
      omega
  unfold overhead Coin.cap
  omega

end BitRace.Replay.Composite.FactorGate
