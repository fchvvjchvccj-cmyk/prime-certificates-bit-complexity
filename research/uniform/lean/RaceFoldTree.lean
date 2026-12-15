import RaceSoloBill

/-! 固定非零缩放可随乘积树逐层平方，树内不做机器计算。 -/
namespace BitRace.PlusTrace.Fold
open Solo Finset Polynomial

variable {p E X C : ℕ} [Fact p.Prime]

theorem scaled (s : ℕ) (u : ZMod p) (hu : u ≠ 0) (he : 0<E) (S : Finset ℕ) (hs : S ⊆ Icc 1 X)
    (hc : ∀ a ∈ S, tau a ≤ C) (hr : ∀ a ∈ S, ((a:ZMod p)*u)^E=1)
    (hx : X^(2^s)<p) :
    S.card^(2^s) ≤ C^(s*2^s)*E := by
  induction s generalizing X C S u with
  | zero =>
    simp only [pow_zero,pow_one,zero_mul,one_mul] at hx ⊢
    have hm : Set.MapsTo (fun a : ℕ => (a:ZMod p)*u) (↑S)
        (↑(nthRootsFinset E (1:ZMod p))) :=
      fun a ha => (mem_nthRootsFinset he _).mpr (hr a ha)
    have hi : Set.InjOn (fun a : ℕ => (a:ZMod p)*u) (↑S) := by
      intro a ha b hb hh
      have hl := (mem_Icc.mp (hs ha)).2.trans_lt hx
      have hub := (mem_Icc.mp (hs hb)).2.trans_lt hx
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hub] using
        congrArg ZMod.val (mul_right_cancel₀ hu hh)
    exact (card_le_card_of_injOn _ hm hi).trans (Duo.root_count _ _)
  | succ s ih =>
    have hp (a) (ha : a ∈ S) : 0<a := (mem_Icc.mp (hs ha)).1
    have hd (z) (hz : z ∈ paired S) :
        z ∈ Icc 1 (X^2) ∧ tau z ≤ C^2 ∧ ((z:ZMod p)*(u*u))^E=1 := by
      obtain ⟨⟨a,b⟩,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hv
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (hp a ha) (hp b hb),?_⟩,?_,?_⟩
      · rw [sq]
        exact Nat.mul_le_mul (mem_Icc.mp (hs ha)).2 (mem_Icc.mp (hs hb)).2
      · rw [tau,Nat.divisors_mul,sq]
        exact card_mul_le.trans (Nat.mul_le_mul (hc a ha) (hc b hb))
      · rw [Nat.cast_mul,mul_mul_mul_comm (a:ZMod p) (b:ZMod p) u u,mul_pow,hr a ha,hr b hb,one_mul]
    rw [pow_succ',pow_mul] at hx ⊢
    have ht := ih (u*u) (mul_ne_zero hu hu) (paired S) (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2.1) (fun z hz => (hd z hz).2.2) hx
    apply (Nat.pow_le_pow_left (double hp hc) _).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_add]
    exact le_of_eq (by congr 2;ring)

end BitRace.PlusTrace.Fold
