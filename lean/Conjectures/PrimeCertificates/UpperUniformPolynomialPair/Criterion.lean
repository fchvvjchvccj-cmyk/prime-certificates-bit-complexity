import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.BalancedOrbit

namespace UniformPair.Single

open Polynomial Finset

variable {F : Type} [Field F] {n u p r : ℕ}

/-- 平移量零恒成立，实际扫描从一开始。 -/
def Rows (n r : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a < n.size*r.sqrt → Congruence n r a

theorem impossible [Fact p.Prime] [CharP F p] (hn : 2 ≤ n)
    (e : u*p = n) (hr : 1 < r) (hrp : r < p)
    (h : Long n r (n.size^2)) (cop : r.Coprime n) (hc : Rows n r)
    (inj : ∀ k, Function.Injective (exponent u p (k := k)))
    {z : F} (hz : IsPrimitiveRoot z r) : False := by
  let t := (points u p r).card
  let k := t.sqrt
  let m := n.size*k
  obtain ⟨hl,hu⟩ := point_bounds e (by omega : 0 < r) h cop
  have hk : 0 < k := Nat.le_sqrt.mpr (by unfold t; omega)
  have le : k ≤ r.sqrt := Nat.sqrt_le_sqrt hu
  have kr : k+1 ≤ r := le.trans_lt (Nat.sqrt_lt.mpr (by nlinarith))
  have hm : m < t := degree_room hl
  have good (a : ℕ) (ha : a < m) : Good F r a u := by
    by_cases h0 : a = 0
    · intro w _
      simp [h0]
    · exact good_cofactor e (hc a (by omega) (ha.trans_le (Nat.mul_le_mul_left _ le)))
  have pos : 0 < r := by omega
  have unique := values_injective pos hrp hm hu good hz
  obtain ⟨x,y,ne,eq⟩ := collide (u := u) (p := p) kr (Nat.lt_succ_sqrt t)
  have bound (w : Grid (k+1)) :
      (X ^ exponent u p w : Polynomial F).natDegree < Fintype.card ↥(range m).powerset := by
    rw [natDegree_X_pow, Fintype.card_coe, card_powerset, card_range]
    exact balanced_bound hn e hk w
  have ev (v : ↥(range m).powerset) (w : Grid (k+1)) :
      (X ^ exponent u p w : Polynomial F).eval (value z v.val) =
      (factors F v.val).eval (z ^ exponent u p w) := by
    rw [eval_pow, eval_X]
    symm
    apply factors_eval hz.pow_eq_one
    intro a ha
    exact ((good a (mem_range.mp (mem_powerset.mp v.property ha))).pow _).mul (good_prime.pow _)
  have pol : (X ^ exponent u p x : Polynomial F) = X ^ exponent u p y := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ unique _ (max_lt (bound x) (bound y))
    intro v
    rw [ev v x, ev v y, (primitive_eq pos hz).mpr eq]
  exact (inj _).ne ne (by simpa only [natDegree_X_pow] using congrArg natDegree pol)

/-- 可独立使用任意满足阶条件的模数。 -/
theorem prime_of_rows (hn : 2 ≤ n) (np : NotPower n) (hr : 1 < r)
    (big : r < n.minFac) (h : Long n r (n.size^2)) (hc : Rows n r) : n.Prime := by
  by_contra composite
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd _
  obtain ⟨q,hq,hdq,hne⟩ := other_prime hn composite hp hd np
  let u := n / p
  have hu : q ∣ u := (Nat.dvd_div_iff_mul_dvd hd).mpr
    ((Nat.coprime_primes hp hq |>.mpr hne.symm).mul_dvd_of_dvd_of_dvd hd hdq)
  have e : u*p = n := Nat.div_mul_cancel hd
  have up : 0 < u := Nat.pos_of_mul_pos_right (e.symm ▸ (show 0 < n by omega))
  have h2 := hq.two_le.trans (Nat.le_of_dvd up hu)
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  have pos : 0 < r := by omega
  have : NeZero (r : E) := ⟨fun eq => big.not_ge (Nat.le_of_dvd pos
    ((CharP.cast_eq_zero_iff E p r).mp eq))⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  exact impossible hn e hr big h (coprime_of_small pos big) hc (grid_inj h2 hp hq hu hne) hz

theorem select_gt_one (hn : 2 ≤ n) : 1 < select n := by
  have sz : 0 < n.size := Nat.lt_size.mpr (by simp; omega)
  have := (select_bounds n).1
  nlinarith

def Test (n : ℕ) : Prop :=
  2 ≤ n ∧ (∀ m, 2 ≤ m → m ≤ select n → m ∣ n → m = n) ∧ NotPower n ∧ Rows n (select n)

theorem test_iff (n : ℕ) : Test n ↔ n.Prime := by
  constructor
  · rintro ⟨hn,trial,np,hc⟩
    by_cases big : select n < n.minFac
    · exact prime_of_rows hn np (select_gt_one hn) big (select_long hn big) hc
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      exact (trial _ hp.two_le (by omega) (Nat.minFac_dvd n)) ▸ hp
  · intro hp
    refine ⟨hp.two_le, ?_, prime_notPower hp, fun a _ _ => prime_congruence hp _ _⟩
    exact fun m hm _ hd => (hp.eq_one_or_self_of_dvd m hd).resolve_left (by omega)

end UniformPair.Single
