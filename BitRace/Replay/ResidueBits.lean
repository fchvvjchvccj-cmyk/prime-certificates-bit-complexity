import BitRace.Replay.ResidueSheet

/-! Bit counts for the auxiliary polynomial sheets only. They
are neither a free input to the machine nor an execution bound. -/
namespace BitRace.ClassBox
open Polynomial Finset
variable {n a F : ℕ} {D : Sheet}

theorem coefficient (pass : D.Checked n F a) (ha : 11 ≤ a) (j : Fin 14) (i : Fin 17) :
    ((D.P j).coeff i.val).natAbs.size ≤ width a j i + 5 := by
  have le := single_le_sum (f := fun t => ((D.P j).coeff t).natAbs * edge a j ^ t)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt)
  have hi := le.trans_lt (pass.2.2.1 j).2.2.1
  rw [← scale ha j.isLt i.isLt,mul_right_comm] at hi
  rw [Nat.size_le,pow_add]
  exact Nat.lt_of_mul_lt_mul_right hi

theorem position (pass : D.Checked n F a) (j : Fin 14) (x : ℕ) (h : x ∈ D.sample j) :
    x.size ≤ (j.val+1)*a+1 := by
  have le := ((pass.2.2.2 j).1.2.2.2.1 x h).2
  rw [edge,radix,← pow_mul,mul_comm] at le
  apply Nat.size_le.mpr
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

def space (a : ℕ) :=
  ∑ j : Fin 14, ((∑ i : Fin 17, (width a j i + 5 + 1)) +
    8 + 138*((j.val+1)*a+1))

theorem closed (ha : 11 ≤ a) : space a = 46858*a+2282 := by
  have line (j : Fin 14) :
      (∑ i : Fin 17, (width a j i + 5 + 1)) + 8 + 138*((j.val+1)*a+1) =
        (2312*a+163) + (j.val+1)*(138*a) := by
    have h := span ha j.isLt
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [show (j.val+1)*(138*a) = 138*((j.val+1)*a) by ring]
    omega
  have t : ∑ j : Fin 14, (j.val+1) = 105 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x+1) 14,sum_add_distrib,sum_range_id]
    norm_num
  unfold space
  simp_rw [line]
  rw [sum_add_distrib,← sum_mul,t,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem linear (hb : 131072 ≤ n.size) :
    space (stride n) + 2*n.size ≤ 735*n.size := by
  rw [closed (large (by omega : 704 ≤ n.size)).1]
  unfold stride
  omega

end BitRace.ClassBox
