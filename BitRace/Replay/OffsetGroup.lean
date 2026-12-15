import BitRace.Replay.OffsetRectangle
import BitRace.Replay.OffsetSplit

/-! Factorization-free divisor step. An exponent is used in the
mathematical implication only. The graph certificate can provide
the hypothesis by local products. -/
namespace BitRace.Offset
open Finset

variable {p n y k : ℕ}

def Flat (n y k : ℕ) := ∀ i, i < 2*k →
  (y+i)^(n-1) ≡ y^(n-1) [MOD n]

theorem full_group (unit : Window n y k) (flat : Flat n y k)
    (pr : p.Prime) (dv : p ∣ n) (small : p < k^2) :
    ∀ u : ZMod p, u ≠ 0 → u^(n-1) = 1 := by
  classical
  let : Fact p.Prime := ⟨pr⟩
  have gt := large unit pr dv
  have pos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h] at small;simp at small
  have hy : (y:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact pr.coprime_iff_not_dvd.mp (by simpa using ((unit 0 (by omega)).of_dvd_right dv).symm)
  let A := (range k).image (fun i : ℕ => (i:ZMod p))
  let B := A.image (fun i => (y:ZMod p)+i)
  have ca : A.card = k := by
    have inj : Set.InjOn (fun i : ℕ => (i:ZMod p)) (range k) := by
      intro i hi j hj eq
      have := mem_range.mp hi
      have := mem_range.mp hj
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt (by omega) (by omega)
    exact (card_image_of_injOn inj).trans (card_range _)
  have cb : B.card = k := (card_image_of_injective A (fun _ _ eq => add_left_cancel eq)).trans ca
  have cover : Fintype.card (ZMod p) < A.card * B.card := by
    rw [ZMod.card,ca,cb,← sq]
    exact small
  apply Moment.trivial _ hy cover
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
  have lt : j+i < 2*k := by have := mem_range.mp hi;have := mem_range.mp hj;omega
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((flat _ lt).of_dvd dv)
  simpa only [Nat.cast_pow,Nat.cast_add,add_assoc] using eq

theorem divides (unit : Window n y k) (flat : Flat n y k)
    (pr : p.Prime) (dv : p ∣ n) (small : p < k^2) : p-1 ∣ n-1 := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have eq : g^(n-1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact full_group unit flat pr dv small _ g.ne_zero
  exact hg ▸ orderOf_dvd_of_pow_eq_one eq

theorem prime_of_flat (hn : 1 < n) (size : n < k^3) (ns : n.sqrt^2 ≠ n)
    (unit : Window n y k) (flat : Flat n y k) : n.Prime := by
  by_contra bad
  obtain ⟨p,q,eq,pp,qp,ne,hp,hq⟩ := pair_of_composite hn size unit ns bad
  exact ne (incompatible eq pp qp (divides unit flat pp ⟨q,eq⟩ hp)
    (divides unit flat qp ⟨p,eq.trans (mul_comm _ _)⟩ hq))

end BitRace.Offset
