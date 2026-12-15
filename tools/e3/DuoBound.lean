import tools.e3.DuoTest

/-! 双轨并行时的全域费用界。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def bound (b : ℕ) := LengthGate.bound b + (33*b+14*b.size+23) +
  (b.size+3)*block b + b + (7*width b+2)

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

def factor (s : ℕ) := 570+(s+2)*(16*s+4)+(s+3)*(56*s+88)

theorem factor_bound (hb : 131072 ≤ b) : bound b ≤ b*factor b.size := by
  have low := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have sq (e : ℕ) (h : 17 ≤ e) : (e+1)^2 ≤ 2^e := by
    induction e, h using Nat.le_induction with
    | base => decide
    | succ e h ih => rw [pow_succ 2 e];nlinarith
  have a := (sq (b.size-1) (by omega)).trans
    (Nat.lt_size.mp (show b.size-1 < b.size by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b.size)] at a
  have small : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold bound LengthGate.bound factor block width cost
  nlinarith

theorem scale (a e t : ℕ) (h : a ≤ e) (base : t*factor (a+1) ≤ 2^a)
    (lo : 17 ≤ a) : t*factor (e+1) ≤ 2^e := by
  induction e, h using Nat.le_induction with
  | base => exact base
  | succ e h ih =>
    have le : factor (e+1+1) ≤ 2*factor (e+1) := by unfold factor;nlinarith
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left t le]

theorem upper (a t : ℕ) (lo : 17 ≤ a) (base : t*factor (a+1) ≤ 2^a)
    (h : 2^a ≤ b) : t*bound b ≤ b^2 := by
  have low := Nat.lt_size.mpr h
  have big := (Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans h
  have m := scale a (b.size-1) t (by omega) base lo
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b.size)] at m
  have le := Nat.lt_size.mp (show b.size - 1 < b.size by omega)
  exact (Nat.mul_le_mul_left t (factor_bound big)).trans
    (by rw [mul_left_comm,sq];exact Nat.mul_le_mul_left b (m.trans le))

theorem limit (h : 131072 ≤ b) : 4*bound b ≤ b^2 := upper 17 4 le_rfl (by decide) h
theorem fine (h : 16777216 ≤ b) : 300*bound b ≤ b^2 := upper 24 300 (by decide) (by decide) h

end BitRace.Replay.Composite.DuoGate
