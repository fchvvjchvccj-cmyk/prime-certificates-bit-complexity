import RaceLiftTest

/-! 以固定上限 B 选取三进指数。允许 B=0，退回原双向判据。
    即使被上限截断，也无需证明选入了全部三因子。 -/
namespace BitRace.PlusTrace.Lift
open Band Route

def depth (B k : ℕ) := Nat.findGreatest (fun j => 3^j ∣ k) B

theorem depth_dvd (B k : ℕ) : 3^(depth B k) ∣ k :=
  Nat.findGreatest_spec (P := fun j => 3^j ∣ k) (Nat.zero_le B) (by simp)

def route (n j : ℕ) : Bool :=
  if n ≤ 2 ∨ n%2=0 ∨ j=0 then both n else
  let k := (n+1)/4
  let s := ones (k-1).bits
  let w := k/2^s/3^j
  if n%4=3 then Lift.plus n s (j-1) w else Lift.minus n s (j-1) w

def decideLift (B n : ℕ) := route n (depth B ((n+1)/4))

theorem route_iff (n j : ℕ) (hj : 3^j ∣ (n+1)/4) : route n j = true ↔ n.Prime := by
  unfold route
  split
  · exact both_iff n
  next h =>
    let k := (n+1)/4
    let s := ones (k-1).bits
    obtain ⟨u,ho,hk⟩ := factor (k-1)
    rw [Nat.sub_add_cancel (by unfold k;omega : 1 ≤ k)] at hk
    change k=2^s*u at hk
    change 3^j ∣ k at hj
    rw [hk] at hj
    obtain ⟨w,hw⟩ := (((show Nat.Coprime 3 2 by decide).pow_left j).pow_right s).dvd_of_dvd_mul_left hj
    rw [hw] at ho hk
    have hd : k/2^s/3^j = w := by
      rw [hk,Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel_left _ (by positivity)]
    have ht : scale s (j-1)*w=4*k := by
      rw [scale,Nat.sub_add_cancel (by omega : 1 ≤ j),hk,pow_add];ring
    change (if n%4=3 then Lift.plus n s (j-1) (k/2^s/3^j)
      else Lift.minus n s (j-1) (k/2^s/3^j)) = true ↔ _
    rw [hd]
    split
    · exact Lift.plus_iff (by unfold k at ht;omega) (by assumption) (Nat.odd_mul.mp ho).2
    · exact Lift.minus_iff (by unfold k at ht;omega) (by omega) (Nat.odd_mul.mp ho).2

theorem all (B n : ℕ) : decideLift B n = true ↔ n.Prime :=
  route_iff n _ (depth_dvd _ _)

theorem same (B n : ℕ) : decideLift B n = both n :=
  Bool.eq_iff_iff.mpr ((all B n).trans (both_iff n).symm)

end BitRace.PlusTrace.Lift
