import BitRace.FiberRace

/-! Count squarefree subproducts below the modulus, without any
independence assumption on their discrete logarithms. -/
namespace BitRace.ShortSeeds.Gap
open Finset EF.Criterion
variable {n a k T : ℕ}

def Has (H : Subgroup (ZMod n)ˣ) (T : ℕ) :=
  ∀ i : ℕ, 0 < i → i ≤ T → ∃ u : (ZMod n)ˣ, u ∈ H ∧ (u : ZMod n) = i

theorem units {H : Subgroup (ZMod n)ˣ} (seed : Has H T) : Seeds n T := by
  intro i pos le
  obtain ⟨u,_,hu⟩ := seed i pos le
  exact (ZMod.isUnit_iff_coprime _ _).mp ⟨u,hu⟩

theorem count [NeZero n] {H : Subgroup (ZMod n)ˣ}
    (seed : Has H (2^a)) (size : (2^a)^k < n) :
    (primesAt a).card.choose k ≤ Nat.card H := by
  classical
  let S := powersetCard k (primesAt a)
  let f (t : Finset ℕ) := ∏ p ∈ t, p
  have small (t) (ht : t ∈ S) : f t < n := by
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp ht
    have le : f t ≤ ∏ _p ∈ t, 2^a := prod_le_prod fun p hp =>
      (Nat.size_le.mp (mem_primesAt.mp (sub hp)).2.le).le
    rw [prod_const,eq] at le
    exact le.trans_lt size
  have back (t) (ht : t ∈ S) : (f t).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp => (mem_primesAt.mp ((mem_powersetCard.mp ht).1 hp)).1
  have get (p : ℕ) (hp : p ∈ primesAt a) : ∃ u : H, ((u.val : (ZMod n)ˣ) : ZMod n) = p := by
    obtain ⟨pr,h⟩ := mem_primesAt.mp hp
    obtain ⟨u,mem,eq⟩ := seed _ pr.pos (Nat.size_le.mp h.le).le
    exact ⟨⟨u,mem⟩,eq⟩
  choose! v hv using get
  let g (t : Finset ℕ) := ∏ p ∈ t, v p
  have rep (t) (ht : t ∈ S) : ((g t).val : ZMod n) = (f t : ZMod n) := by
    change ((H.subtype (∏ p ∈ t, v p)) : ZMod n) = _
    unfold f
    rw [map_prod,Units.coe_prod,Nat.cast_prod]
    exact prod_congr rfl fun _ hp => hv _ ((mem_powersetCard.mp ht).1 hp)
  rw [← card_powersetCard,Nat.card_eq_fintype_card,← card_univ]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_univ _
  · intro t ht s hs eq
    have same := (rep t ht).symm.trans ((congrArg (fun y : H => (y.val : ZMod n)) eq).trans (rep s hs))
    have actual := ((ZMod.natCast_eq_natCast_iff _ _ _).mp same).eq_of_lt_of_lt (small t ht) (small s hs)
    exact (back t ht).symm.trans ((congrArg Nat.primeFactors actual).trans (back s hs))

theorem choose_price {P D : ℕ} (many : 2^a < 6*a*P)
    (room : 12*a*k ≤ 2^a) (lim : P.choose k ≤ D) :
    (2^a)^k ≤ (12*a*k)^k * D := by
  have pos : 0 < a := by by_contra! h;rw [Nat.eq_zero_of_le_zero h] at many;omega
  have two : 2*k ≤ P := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 6*a)
    exact (show 6*a*(2*k)=12*a*k by ring).le.trans (room.trans many.le)
  have size : 2^a ≤ 12*a*(P+1-k) := by
    apply many.le.trans
    calc
      _ ≤ 6*a*(2*(P+1-k)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have low := Nat.pow_sub_le_descFactorial P k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at low
  have base := low.trans (Nat.mul_le_mul (Nat.factorial_le_pow k) lim)
  refine (Nat.pow_le_pow_left size k).trans ?_
  rw [mul_pow,mul_pow (12*a) k, mul_assoc]
  exact Nat.mul_le_mul_left _ base

end BitRace.ShortSeeds.Gap
