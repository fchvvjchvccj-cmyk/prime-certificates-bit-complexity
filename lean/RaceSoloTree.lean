import RaceSoloMean

/-! 用二叉树组织坏底数的乘积。每层相同乘积的重数由约数个数控制。
    整棵树只存在于证明，不改变制证和验证算法。 -/
namespace BitRace.PlusTrace.Solo
open Finset Polynomial
open scoped Pointwise

def paired (S : Finset ℕ) := (S ×ˢ S).image (fun v => v.1*v.2)

theorem double {S : Finset ℕ} {C : ℕ}
    (pos : ∀ a ∈ S, 0<a) (cost : ∀ a ∈ S, tau a≤C) :
    S.card^2 ≤ C^2*(paired S).card := by
  rw [sq,← card_product]
  apply card_le_mul_card_image
  intro n hn
  obtain ⟨⟨a,b⟩,hv,rfl⟩ := mem_image.mp hn
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  have hp := Nat.mul_pos (pos a ha) (pos b hb)
  apply le_trans _ (show tau (a*b) ≤ C^2 from by
    rw [tau,Nat.divisors_mul,sq]
    exact card_mul_le.trans (Nat.mul_le_mul (cost a ha) (cost b hb)))
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨i,j⟩ h
    have he : i*j=a*b := (mem_filter.mp h).2
    exact Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right _ _,hp.ne'⟩
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
    change i=k at he;subst k
    have hx := mem_filter.mp h
    have hy := mem_filter.mp h'
    have eq : i*j=i*l := hx.2.trans hy.2.symm
    rw [Nat.mul_left_cancel (pos i (mem_product.mp hx.1).1) eq]

variable {p E X C : ℕ} [Fact p.Prime]

theorem tree (s : ℕ) (he : 0<E) (S : Finset ℕ) (hs : S ⊆ Icc 1 X)
    (hc : ∀ a ∈ S, tau a ≤ C) (hr : ∀ a ∈ S, (a:ZMod p)^E=1)
    (hx : X^(2^s)<p) :
    S.card^(2^s) ≤ C^(s*2^s)*E := by
  induction s generalizing X C S with
  | zero =>
    simp only [pow_zero,pow_one,zero_mul,one_mul] at hx ⊢
    have hm : Set.MapsTo (fun a : ℕ => (a:ZMod p)) (↑S)
        (↑(nthRootsFinset E (1:ZMod p))) :=
      fun a ha => (mem_nthRootsFinset he _).mpr (hr a ha)
    have hi : Set.InjOn (fun a : ℕ => (a:ZMod p)) (↑S) := by
      intro a ha b hb hh
      have hl := (mem_Icc.mp (hs ha)).2.trans_lt hx
      have hu := (mem_Icc.mp (hs hb)).2.trans_lt hx
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hu] using congrArg ZMod.val hh
    exact (card_le_card_of_injOn _ hm hi).trans (Duo.root_count _ _)
  | succ s ih =>
    have hp (a) (ha : a ∈ S) : 0<a := (mem_Icc.mp (hs ha)).1
    have hd (z) (hz : z ∈ paired S) :
        z ∈ Icc 1 (X^2) ∧ tau z ≤ C^2 ∧ (z:ZMod p)^E=1 := by
      obtain ⟨⟨a,b⟩,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hv
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (hp a ha) (hp b hb),?_⟩,?_,?_⟩
      · rw [sq]
        exact Nat.mul_le_mul (mem_Icc.mp (hs ha)).2 (mem_Icc.mp (hs hb)).2
      · rw [tau,Nat.divisors_mul,sq]
        exact card_mul_le.trans (Nat.mul_le_mul (hc a ha) (hc b hb))
      · rw [Nat.cast_mul,mul_pow,hr a ha,hr b hb,one_mul]
    rw [pow_succ',pow_mul] at hx ⊢
    have ht := ih (paired S) (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2.1) (fun z hz => (hd z hz).2.2) hx
    apply (Nat.pow_le_pow_left (double hp hc) _).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_add]
    exact le_of_eq (by congr 2;ring)

end BitRace.PlusTrace.Solo
