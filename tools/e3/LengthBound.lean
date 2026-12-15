import tools.e3.LengthPath

/-! 按二次幂分块估计试加总次数，并将总费用压进位长平方的十六分之一。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem dyadic (b s : ℕ) : harmonic b (2^s) ≤ (s+1)*b := by
  induction s with
  | zero => simp [harmonic]
  | succ s ih =>
    unfold harmonic at *
    rw [pow_succ,mul_two,Finset.sum_range_add,Nat.succ_mul (s+1)]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^s), b/2^s := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.div_le_div_left (by omega) (by positivity)
      _ = 2^s*(b/2^s) := by simp
      _ ≤ b := Nat.mul_div_le _ _

theorem bounded (h : 1 < b) : finish b (.inl boot) 0 0 (b*(b.size+2)) := by
  have w : harmonic b b ≤ harmonic b (2^b.size) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.size_le.mp le_rfl).le)
  have a := le_trans w (dyadic b b.size)
  obtain ⟨y,i,j,p,ok,t⟩ := trial b (b-1) 1 1 le_rfl h (by omega)
    (by intro m hm top;omega)
  refine ⟨y,i,j+1,.step (by omega) (.inl rfl) p,ok,?_⟩
  rw [mul_comm,Nat.succ_mul (b.size+1)]
  omega

def bound (b : ℕ) := 13*b + 11*b.size + 9 + b*(b.size+2)*cost 3 b.size

def factor (s : ℕ) := 30 + (s+2)*(16*s+4)
theorem scale (e : ℕ) (he : 17 ≤ e) : 16 * factor (e+1) ≤ 2^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e h ih =>
    rw [pow_succ]
    unfold factor at *
    nlinarith

theorem limit (h : 131072 ≤ b) : 16 * bound b ≤ b^2 := by
  have low := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have eq : b.size - 1 + 1 = b.size := by omega
  have m := scale (b.size-1) (by omega)
  rw [eq] at m
  have le := Nat.lt_size.mp (show b.size - 1 < b.size by omega)
  have small : b.size ≤ b := by
    apply Nat.size_le.mpr
    exact Nat.lt_two_pow_self
  calc
    _ ≤ b * (16 * factor b.size) := by unfold bound factor cost; nlinarith
    _ ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (m.trans le)

end BitRace.Replay.Composite.LengthGate
