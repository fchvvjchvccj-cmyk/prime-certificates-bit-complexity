import BitRace.NormRace

/-! A small polynomial vanishing at a chosen root, without a
uniqueness condition on the other roots. -/
namespace BitRace.LocalNorm.Short
open Finset Polynomial
variable {p k H : ℕ}

def Height (f : ℤ[X]) (H : ℕ) := ∀ i, (f.coeff i).natAbs ≤ H
abbrev Box (k H : ℕ) := Fin k → Fin H

noncomputable def unpack (u : Box k H) : ℤ[X] :=
  ∑ i : Fin k, C ((u i).val : ℤ) * X^i.val

theorem get (u : Box k H) (i : Fin k) :
    (unpack u).coeff i.val = (u i).val := by
  rw [unpack,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right (fun eq => ne (Fin.ext eq.symm))]
  · simp

theorem inj : Function.Injective (unpack (k := k) (H := H)) := by
  intro u v h
  funext i
  apply Fin.ext
  have same := congrArg (fun P : ℤ[X] => P.coeff i.val) h
  rw [get,get] at same
  exact_mod_cast same

theorem degree (u : Box k H) (pos : 0 < k) : (unpack u).natDegree < k := by
  refine lt_of_le_of_lt ?_ (show k-1 < k by omega)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem vanishes [Fact p.Prime] (r : ZMod p) (pos : 0 < k) (room : p < H^k) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree < k ∧ Height f (H-1) ∧ (reduce (ZMod p) f).eval r = 0 := by
  let tag (u : Box k H) := (reduce (ZMod p) (unpack u)).eval r
  have card : Fintype.card (ZMod p) < Fintype.card (Box k H) := by
    simp only [ZMod.card,Box,Fintype.card_fun,Fintype.card_fin]
    exact room
  obtain ⟨u,v,ne,share⟩ := Fintype.exists_ne_map_eq_of_card_lt tag card
  have deg := lt_of_le_of_lt (natDegree_sub_le (unpack u) (unpack v))
    (max_lt (degree _ pos) (degree _ pos))
  refine ⟨unpack u-unpack v,sub_ne_zero.mpr (fun h => ne (inj h)),deg,?_,?_⟩
  · intro i
    by_cases hi : i < k
    · rw [coeff_sub,get u ⟨i,hi⟩,get v ⟨i,hi⟩]
      have a := (u ⟨i,hi⟩).isLt
      have b := (v ⟨i,hi⟩).isLt
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · rw [reduce,Polynomial.map_sub,eval_sub,sub_eq_zero]
    exact share

end BitRace.LocalNorm.Short
