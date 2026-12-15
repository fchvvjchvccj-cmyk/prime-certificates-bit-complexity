import tools.e3.ForceOrder

/-! 素数时的存在性，以及如何使用已有阶证书中的幂。这里不把离散对数当算法。 -/
namespace BitRace.Force
variable {n p s R : ℕ}

theorem cyclic (hp : p.Prime) (d : R ∣ p-1) :
    ∃ x : ZMod p, orderOf x=R := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have h : orderOf (g : ZMod p) = p-1 := orderOf_units.trans hg
  exact ⟨_,orderOf_pow_orderOf_div (x:=(g : ZMod p)) (by rw [h];have := hp.one_lt;omega)
    (by rwa [h])⟩

theorem prime_dyadic (hp : p.Prime) (d : 2^(s+1) ∣ p-1) :
    ∃ v : ℕ, v<p ∧ v^(2^s)+1 ≡ 0 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := cyclic hp d
  obtain ⟨a,b⟩ := (orderOf_eq_iff (by positivity)).mp hx
  rw [pow_succ,pow_mul] at a
  have h := (sq_eq_one_iff.mp a).resolve_left
    (b (2^s) (Nat.pow_lt_pow_right (by decide) (by omega)) (by positivity))
  refine ⟨x.val,ZMod.val_lt x,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,
    Nat.cast_one,Nat.cast_zero,h,neg_add_cancel]

theorem prime_strict (hp : p.Prime) (pos : 0 < R) (d : R ∣ p-1) :
    ∃ w : ℕ, w<p ∧ Strict p R w := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := cyclic hp d
  obtain ⟨a,b⟩ := (orderOf_eq_iff pos).mp hx
  refine ⟨x.val,ZMod.val_lt x,?_,?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val,a]
  intro r pr dv
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro bad
  have h := (Nat.modEq_iff_dvd' (by have := hp.one_lt;omega : 1 ≤ x.val^(R/r)+p)).mpr bad
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
    ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero] at h
  exact b _ (Nat.div_lt_self pos pr.one_lt) (Nat.div_pos (Nat.le_of_dvd pos dv) pr.pos) h.symm

theorem reuse {a F : ℕ} (d : 2^(s+1) ∣ F) (h : a^(F/2)+1 ≡ 0 [MOD n]) :
    (a^(F/2^(s+1)))^(2^s)+1 ≡ 0 [MOD n] := by
  obtain ⟨k,rfl⟩ := d
  rw [Nat.mul_div_cancel_left _ (by positivity),← pow_mul]
  rw [pow_succ,mul_comm (2^s),mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    mul_comm (2^s)] at h
  exact h

end BitRace.Force
