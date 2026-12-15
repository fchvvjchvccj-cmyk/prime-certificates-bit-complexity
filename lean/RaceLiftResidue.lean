import RaceLiftSelect

/-! 按低位在先的顺序维护归一化余数。除二在奇模数下可逆，
    因而只要保存一个余数就能识别三进指数。 -/
namespace BitRace.PlusTrace.Lift.Read
open Replay

abbrev R (B : ℕ) := Fin (3^B)

def small (B v : ℕ) : R B := ⟨v%3^B,Nat.mod_lt _ (by positivity)⟩

variable {B : ℕ}

def step (r : R B) (b : Bool) : R B :=
  small B ((r.val+b.toNat)*((3^B+1)/2))

theorem twice (r : R B) (b : Bool) :
    2*(step r b).val ≡ r.val+b.toNat [MOD 3^B] := by
  have hh : 2*((3^B+1)/2) = 3^B+1 := by
    obtain ⟨j,hj⟩ := (show Odd ((3:ℕ)^B) from (show Odd (3:ℕ) by decide).pow)
    omega
  refine ((Nat.mod_modEq _ (3^B)).mul_left 2).trans ?_
  rw [mul_left_comm,hh, mul_add,mul_one,add_comm]
  exact Nat.modEq_of_dvd (by simp)

theorem depth_eq {x y : ℕ} (h : x ≡ y [MOD 3^B]) : depth B x = depth B y := by
  have bound (n : ℕ) : 3^(depth B n) ∣ 3^B := pow_dvd_pow _ (Nat.findGreatest_le B)
  apply le_antisymm
  · exact Nat.le_findGreatest (P := fun j => 3^j ∣ y) (Nat.findGreatest_le B)
      ((h.dvd_iff (bound x)).mp (depth_dvd B x))
  · exact Nat.le_findGreatest (P := fun j => 3^j ∣ x) (Nat.findGreatest_le B)
      ((h.dvd_iff (bound y)).mpr (depth_dvd B y))

theorem twice_depth (B x : ℕ) : depth B (2*x) = depth B x := by
  apply le_antisymm
  · apply Nat.le_findGreatest (P := fun j => 3^j ∣ x) (Nat.findGreatest_le B)
    exact ((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left (depth_dvd B (2*x))
  · apply Nat.le_findGreatest (P := fun j => 3^j ∣ 2*x) (Nat.findGreatest_le B)
    exact dvd_mul_of_dvd_right (depth_dvd B x) _

theorem fold (n : ℕ) (r : R B) :
    depth B (n.bits.foldl step r).val = depth B (r.val+n) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases hn : n=0
    · subst n;rfl
    have nextBit (b : Bool) (m : ℕ) (h : n=Nat.bit b m) :
        depth B (n.bits.foldl step r).val = depth B (r.val+n) := by
      have he := h
      rw [Nat.bit_val] at he
      rw [h,Nat.bits_append_bit _ _ (by cases b <;> simp_all),List.foldl_cons,
        ih m (by omega),← twice_depth B ((step r b).val+m),mul_add,Nat.bit_val]
      apply depth_eq
      rw [show r.val+(2*m+b.toNat)=r.val+b.toNat+2*m by omega]
      exact (twice r b).add_right _
    rcases Nat.even_or_odd n with ⟨m,h⟩|⟨m,h⟩
    · exact nextBit false m (by rw [Nat.bit_val];simp;omega)
    · exact nextBit true m (by rw [Nat.bit_val];simp;omega)

end BitRace.PlusTrace.Lift.Read
