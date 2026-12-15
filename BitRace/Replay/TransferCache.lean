import BitRace.Replay.TransferEvery

/-! One vector of h integer traces suffices for every subsequent
polynomial request. No algebraic coordinates are stored. -/
namespace BitRace.PowerClass.Scalar.Transfer
open Finset Polynomial
variable {h : ℕ}

noncomputable def cache (h : ℕ) (L : ℤ[X]) (i : ℕ) := sumAt h (L*X^i)

noncomputable def dot (h : ℕ) (u : ℕ → ℤ) (G : ℤ[X]) :=
  ∑ i ∈ range h, (G%ₘ(X^h-C 1)).coeff i * u i

theorem dot_eq (pos : 0 < h) (L G : ℤ[X]) :
    dot h (cache h L) G = sumAt h (L*G) := by
  let : NeZero (h:ℂ) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ h
  let A := G%ₘ(X^h-C 1)
  have ne : (X^(h:ℕ)-C (1:ℤ)) ≠ 1 := by
    intro e
    have d := congrArg natDegree e
    rw [natDegree_X_pow_sub_C,natDegree_one] at d
    omega
  have deg : A.natDegree < h :=
    (natDegree_modByMonic_lt _ (monic_X_pow_sub_C _ pos.ne') ne).trans_eq
      (natDegree_X_pow_sub_C _)
  apply Int.cast_injective (α := ℂ)
  rw [dot,Int.cast_sum,trace_eval hz pos]
  simp_rw [cache,Int.cast_mul,trace_eval hz pos,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have root := (mem_primitiveRoots pos).mp hx
  have e : (LocalNorm.reduce ℂ A).eval x = (LocalNorm.reduce ℂ G).eval x := by
    unfold A
    rw [modByMonic_eq_sub_mul_div]
    simp [LocalNorm.reduce,root.pow_eq_one]
  conv_rhs => rw [LocalNorm.reduce,Polynomial.map_mul,eval_mul]
  change _ = (LocalNorm.reduce ℂ L).eval x*(LocalNorm.reduce ℂ G).eval x
  rw [← e]
  conv_rhs => rhs;rw [LocalNorm.reduce,eval_eq_sum_range' (n := h)
    (natDegree_map_le.trans_lt deg)]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [A,LocalNorm.reduce,Polynomial.map_mul,Polynomial.map_pow,map_X,
    eval_mul,eval_pow,eval_X,coeff_map,Int.coe_castRingHom]
  ring

theorem cached (p t c : ℕ) (Q G : ℤ[X]) (pos : 0 < h) :
    readback p h t c Q G =
      ((dot h (cache h (weight p h t c Q)) G : ZMod p) * (divisor p h c Q:ZMod p)⁻¹).val := by
  rw [dot_eq pos,readback]

end BitRace.PowerClass.Scalar.Transfer
