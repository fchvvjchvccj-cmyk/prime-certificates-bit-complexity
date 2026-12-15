import BitRace.OffsetRace

/-! A contrast supported on units. No assumption that all nonzero
elements of the residue ring are units. -/
namespace BitRace.ShortSeeds
open Finset

variable {M D : ℕ} {g : ZMod M}

def member (g x : ZMod M) := ∃ k : ℕ, g^k = x

theorem power (eq : g^D = 1) {x : ZMod M} (h : member g x) : x^D = 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [← pow_mul,mul_comm k,pow_mul,eq,one_pow]

theorem reversible (pos : 0 < D) (eq : g^D = 1) {x : ZMod M} (h : member g x)
    (z : ZMod M) : member g (z*x) ↔ member g z := by
  obtain ⟨k,rfl⟩ := h
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l+(D-1)*k,?_⟩
    rw [pow_add,hl,mul_assoc,← pow_add,show k+(D-1)*k = D*k by
      rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left k pos;omega,pow_mul,eq,one_pow,mul_one]
  · rintro ⟨l,hl⟩
    exact ⟨l+k,by rw [pow_add,hl]⟩

theorem invertible (pos : 0 < D) (eq : g^D = 1) {x : ZMod M} (h : member g x) :
    IsUnit x := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨x^(D-1),by rw [← pow_succ',Nat.sub_add_cancel pos,power eq h]⟩

noncomputable def flag (g x : ZMod M) : ℚ := by
  classical
  exact if member g x then 1 else 0

noncomputable def color (g : ZMod M) (u : (ZMod M)ˣ) (x : ZMod M) : ℚ :=
  flag g x - flag g (u*x)

theorem color_cases (g : ZMod M) (u : (ZMod M)ˣ) (x : ZMod M) :
    color g u x = 0 ∨ color g u x = 1 ∨ color g u x = -1 := by
  unfold color flag
  split_ifs <;> norm_num

theorem color_one {u : (ZMod M)ˣ} (bad : ¬ member g u) : color g u 1 = 1 := by
  have one : member g 1 := ⟨0,pow_zero _⟩
  simp [color,flag,one,bad]

theorem invariant (pos : 0 < D) (eq : g^D = 1) {x : ZMod M} (h : member g x)
    (u : (ZMod M)ˣ) (z : ZMod M) : color g u (z*x) = color g u z := by
  have move (a : ZMod M) : flag g (a*x) = flag g a := by
    unfold flag
    by_cases m : member g a
    · rw [ite_eq_left ((reversible pos eq h a).mpr m),ite_eq_left m]
    · rw [ite_eq_right (mt (reversible pos eq h a).mp m),ite_eq_right m]
  rw [color,color,← mul_assoc,move,move]

theorem supported (pos : 0 < D) (eq : g^D = 1)
    (u : (ZMod M)ˣ) (x : ZMod M) (nz : color g u x ≠ 0) : IsUnit x := by
  by_cases h : member g x
  · exact invertible pos eq h
  by_cases t : member g (u*x)
  · exact isUnit_of_mul_isUnit_right (invertible pos eq t)
  · exact (nz (by simp [color,flag,h,t])).elim

theorem mean [NeZero M] (g : ZMod M) (u : (ZMod M)ˣ) : ∑ x, color g u x = 0 := by
  rw [show (fun x => color g u x) = fun x => flag g x - flag g (u*x) from rfl,
    sum_sub_distrib,sub_eq_zero]
  exact (Fintype.sum_bijective _ u.mulLeft_bijective _ (flag g) fun _ => rfl).symm

end BitRace.ShortSeeds
