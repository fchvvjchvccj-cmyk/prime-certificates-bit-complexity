import RaceStrideWindow

/-! 两个不同的低段共享同一输出高段函数时，高段只能取至多七个值。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem difference (hp : 8<p) {a b : ZMod p} (hne : a≠b) (c : ZMod p)
    (T : Finset (ZMod p)) (hit : ∀ y ∈ T, (a+y)^8-(b+y)^8=c) :
    T.card ≤ 7 := by
  classical
  let f : Polynomial (ZMod p) := (X+C a)^8-(X+C b)^8-C c
  have lead : f.coeff 7≠0 := by
    have h : (8:ZMod p)≠0 := by
      exact_mod_cast (show ((8:ℕ):ZMod p)≠0 from fun e =>
        Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff _ _).mp e))
    norm_num [f,coeff_X_add_C_pow,show Nat.choose 8 7=8 by decide]
    exact fun e => hne (mul_right_cancel₀ h (sub_eq_zero.mp e))
  have hn : f≠0 := fun he => lead (by rw [he,coeff_zero])
  have hd : f.natDegree≤7 := by
    have h : f.natDegree≤8 := by unfold f;compute_degree
    by_contra! hh
    have he : f.natDegree=8 := by omega
    have hz : f.coeff f.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
    rw [he] at hz
    simp [f,coeff_X_add_C_pow] at hz
  have sub : T ⊆ f.roots.toFinset := by
    intro y hy
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hn).mpr
    simp only [IsRoot,f,eval_sub,eval_pow,eval_add,eval_X,eval_C]
    rw [add_comm y a,add_comm y b,hit y hy,sub_self]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))

end BitRace.PlusTrace.Turn.Stream
