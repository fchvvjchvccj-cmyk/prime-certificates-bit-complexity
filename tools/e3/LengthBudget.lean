import tools.e3.LengthPeer

/-! 验证者时限与素数重试分开核算。扩大渐近费用的起点，无需改变机内的小数分流阈值。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem scale300 (e : ℕ) (he : 22 ≤ e) : 300 * factor (e+1) ≤ 2^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e h ih =>
    rw [pow_succ]
    unfold factor at *
    nlinarith

theorem fine (h : 4194304 ≤ b) : 300 * bound b ≤ b^2 := by
  have low := Nat.lt_size.mpr (show 2^22 ≤ b by omega)
  have eq : b.size - 1 + 1 = b.size := by omega
  have m := scale300 (b.size-1) (by omega)
  rw [eq] at m
  have le := Nat.lt_size.mp (show b.size - 1 < b.size by omega)
  have small : b.size ≤ b := by
    apply Nat.size_le.mpr
    exact Nat.lt_two_pow_self
  calc
    _ ≤ b * (300 * factor b.size) := by unfold bound factor cost; nlinarith
    _ ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (m.trans le)

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

theorem packed_bound (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    103*(Coin.base K b+9) ≤ b^2 := by
  have h := Dispatch.tight hk hb
  rw [← Focus.paid] at h
  have u := Focus.Engine.pack_mono (show 1 ≤ WordScan.width b from WordScan.width_pos b) K b
  rw [Coin.base,Brief.one]
  unfold Focus.baseFee at h
  omega

def overhead (K b t : ℕ) := t+9+Coin.base K b

theorem short_room (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (s : schedule n j) :
    overhead K n.size j < CM.V n.size := by
  have := packed_bound hk hb
  have := schedule_limit (by omega) s
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  unfold overhead
  omega

theorem rich (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (s : schedule n j)
    (big : 4194304 ≤ n.size ∨ n ≠ ones n.size) :
    2*overhead K n.size j + Coin.cap n.size < CM.V n.size := by
  have a := packed_bound hk hb
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have f : 300*(j+3) ≤ n.size^2 := by
    unfold schedule at s
    split at s
    · obtain ⟨_,_,_,ok,le,rfl⟩ := s
      exact (Nat.mul_le_mul_left 300 (affordable ok.1 le)).trans (fine (by tauto))
    · obtain ⟨_,_,le,rfl⟩ := s
      have := Ternary.full_budget (by omega) le
      omega
  unfold overhead Coin.cap
  omega

end BitRace.Replay.Composite.LengthGate
