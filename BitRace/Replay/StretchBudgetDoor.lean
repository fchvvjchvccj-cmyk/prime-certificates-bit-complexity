import BitRace.Replay.StretchBlockEngine

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Replay
variable {K n : ℕ} {S : Type}

theorem safe (odd : Odd n) (hit : reject K n=true) : ¬n.Prime := by
  have : NeZero n := ⟨odd.pos.ne'⟩
  rw [(positive K).1] at hit
  exact Fast.sound odd hit

theorem truth (odd : Odd n) (P : Plan S) (u : Wire K) (β : Bool)
    (finish : reject K n=false → (P.yes n β=true ↔ n.Prime)) :
    (lift u P).yes n β=true ↔ n.Prime := by
  change accept K n (P.yes n β)=true ↔ _
  cases h : reject K n with
  | true =>
    rw [accept,ite_eq_left h]
    exact iff_of_false (by decide) (safe odd h)
  | false =>
    rw [accept,ite_eq_right (by simp [h])]
    exact finish h

theorem prime (hp : n.Prime) (odd : Odd n) (P : Plan S) (u : Wire K) (β : Bool) :
    (lift u P).yes n β=P.yes n β ∧
    (lift u P).ticks n β=spent K n+P.ticks n β := by
  have openLane : reject K n≠true := fun h => safe odd h hp
  simp only [lift,accept,cost,ite_eq_right openLane,and_self]

theorem price (hk : 16384≤K) (hb : 8*K≤n.size) (odd : Odd n) :
    25*spent K n < 2*n.size^2 := by
  have : NeZero n := ⟨odd.pos.ne'⟩
  rw [(positive K).2]
  exact absolute hk hb rfl

theorem net (P : Plan S) (u : Wire K) (β : Bool)
    (hk : 16384≤K) (hb : 8*K≤n.size) (odd : Odd n)
    (h : reject K n=false → P.ticks n β≤14*n.size^2/25) :
    25*(lift u P).ticks n β<16*n.size^2 := by
  have rate := price hk hb odd
  change 25*cost K n (P.ticks n β)<_
  unfold cost
  split
  · omega
  · rename_i h0
    have := h (Bool.eq_false_iff.mpr h0)
    omega

theorem prime_cap (P : Plan S) (u : Wire K) (β : Bool)
    (hk : 16384≤K) (hb : 8*K≤n.size) (odd : Odd n)
    (h : reject K n=false → P.ticks n β≤14*n.size^2/25) :
    (lift u P).ticks n β≤16*n.size^2/25 := by
  have := net P u β hk hb odd h
  omega

theorem strict_deadline (P : Plan S) (u : Wire K) (β : Bool)
    (hk : 16384≤K) (hb : 8*K≤n.size) (odd : Odd n)
    (front cap : ℕ) (room : front+16*n.size^2/25≤cap)
    (rest : reject K n=false → front+spent K n+P.ticks n β<cap) :
    front+(lift u P).ticks n β<cap := by
  have rate := price hk hb odd
  have large := Nat.pow_le_pow_left (show 2≤n.size by omega) 2
  change front+cost K n (P.ticks n β)<cap
  unfold cost
  split
  · omega
  · rename_i h0
    have := rest (Bool.eq_false_iff.mpr h0)
    omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door
