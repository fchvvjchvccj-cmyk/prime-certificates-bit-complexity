import BitRace.ClassRace

/-! One short multiplier for the next-to-lowest digit. The proof
uses two equal bins. Any independently computed pair can be checked. -/
namespace BitRace.DigitClass
open Finset
variable {D F B A x y i j s : ℕ} {t : ℤ}

def Near (F D A s : ℕ) (t : ℤ) :=
  0 < s ∧ s ≤ A ∧ -(F:ℤ) < t*A ∧ t*A < F ∧
    (F:ℤ) ∣ (s:ℤ)*D - t

def bin (F D A i : ℕ) := (i*D%F)*A/F

theorem closer (pos : 0 < F) (h : bin F D A i = bin F D A j) :
    (↑(i*D%F) - ↑(j*D%F) : ℤ)*A < F := by
  unfold bin at h
  have e := Nat.mod_add_div ((i*D%F)*A) F
  have v := Nat.mod_add_div ((j*D%F)*A) F
  have z := Nat.mod_lt ((i*D%F)*A) pos
  rw [h] at e
  have l : i*D%F*A < F+j*D%F*A := by omega
  rw [sub_mul,sub_lt_iff_lt_add]
  exact_mod_cast l

theorem packet (pos : 0 < F) (rank : j < i) (le : i ≤ A)
    (h : bin F D A i = bin F D A j) : ∃ s t, Near F D A s t := by
  refine ⟨i-j,(↑(i*D%F) - ↑(j*D%F) : ℤ),by omega,by omega,?_,closer pos h,?_⟩
  · have e := closer pos h.symm
    rw [sub_mul] at e ⊢
    omega
  · let m := i*D/F
    let n := j*D/F
    refine ⟨(m:ℤ)-n,?_⟩
    have e : (↑(i*D%F):ℤ) + (F:ℤ)*m = (i:ℤ)*D := by
      exact_mod_cast Nat.mod_add_div (i*D) F
    have q : (↑(j*D%F):ℤ) + (F:ℤ)*n = (j:ℤ)*D := by
      exact_mod_cast Nat.mod_add_div (j*D) F
    rw [Nat.cast_sub rank.le]
    linarith

theorem near (pos : 0 < F) (size : 0 < A) (D : ℕ) : ∃ s t, Near F D A s t := by
  let f (i : Fin (A+1)) : Fin A := ⟨bin F D A i.val,by
    unfold bin
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [mul_comm A F]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ pos) size⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have same : bin F D A i.val = bin F D A j.val := congrArg Fin.val e
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with l|g
  · exact packet pos l (by omega) same.symm
  · exact packet pos g (by omega) same

end BitRace.DigitClass
