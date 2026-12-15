import Conjectures.PrimeCertificates.UniformPairResearch.SingleCriterion

/-! 改编自协作提交 R0001 的 BalancedOrbit 与 SingleCriterion。
    用正平移 X+i，缩小对最小素因子的要求，并去掉逐项试除。
    原来的单模数模块与冻结语义保持原样。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair UniformPair.Single Polynomial Finset

variable {F : Type} [Field F] {n u p r a m : ℕ}

noncomputable def plusFactors (F : Type) [Field F] (s : Finset ℕ) : Polynomial F :=
  ∏ i ∈ s, (X + C (i : F))

noncomputable def plusValue (z : F) (s : Finset ℕ) := (plusFactors F s).eval z

theorem plus_degree (s : Finset ℕ) : (plusFactors F s).natDegree ≤ s.card := by
  apply (natDegree_prod_le s _).trans
  simp only [natDegree_X_add_C,sum_const,smul_eq_mul,mul_one,le_refl]

theorem plus_root [CharP F p] {s : Finset ℕ} (ha : a < p)
    (hs : ∀ i ∈ s, i < p) : (plusFactors F s).eval (-(a : F)) = 0 ↔ a ∈ s := by
  simp only [plusFactors, eval_prod, eval_add, eval_X, eval_C, prod_eq_zero_iff,
    neg_add_eq_zero]
  constructor
  · rintro ⟨i, hi, eq⟩
    have h : i = a := CharP.natCast_injOn_Iio F p (hs i hi) ha eq.symm
    exact h ▸ hi
  · exact fun h => ⟨a,h,rfl⟩

def Positive (F : Type) [Field F] (r i m : ℕ) : Prop :=
  ∀ z : F, z ^ r = 1 → (z + i)^m = z^m + i

theorem Positive.mul {i j : ℕ} (hi : Positive F r a i) (hj : Positive F r a j) :
    Positive F r a (i*j) := by
  intro z hz
  rw [pow_mul, hi z hz, pow_mul]
  exact hj _ (by rw [pow_right_comm, hz, one_pow])

theorem Positive.pow {i : ℕ} (h : Positive F r a i) (j : ℕ) :
    Positive F r a (i^j) := by
  induction j with
  | zero => intro z _; simp
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem plus_prime [Fact p.Prime] [CharP F p] : Positive F r a p := by
  intro z _
  have h : (a : F)^p = a := map_natCast (frobenius F p) a
  rw [add_pow_char,h]

theorem plus_eval {s : Finset ℕ} {z : F} (hz : z^r = 1)
    (h : ∀ i ∈ s, Positive F r i m) :
    (plusFactors F s).eval (z^m) = ((plusFactors F s).eval z)^m := by
  simp only [plusFactors, eval_prod, eval_add, eval_X, eval_C, ← prod_pow]
  exact prod_congr rfl (fun i hi => (h i hi z hz).symm)

def Plus (n r a : ℕ) : Prop :=
  (X ^ r - 1 : Polynomial (ZMod n)) ∣
    (X+C (a : ZMod n))^n - (X^n+C (a : ZMod n))

theorem plus_of_prime (hp : n.Prime) (r a : ℕ) : Plus n r a := by
  let : Fact n.Prime := ⟨hp⟩
  unfold Plus
  rw [add_pow_char,← map_pow,ZMod.pow_card,sub_self]
  exact dvd_zero _

theorem plus_cofactor [Fact p.Prime] [CharP F p] (e : u*p = n) (hc : Plus n r a) :
    Positive F r a u := by
  intro z hz
  have hd : p ∣ n := e ▸ dvd_mul_left p u
  let φ := eval₂RingHom (ZMod.castHom hd F) z
  have hX : φ X = z := by simp [φ]
  have hC : φ (C (a : ZMod n)) = (a : F) := by simp [φ]
  have hh := map_dvd φ hc
  rw [map_sub,map_pow,hX,hz,map_one,sub_self,zero_dvd_iff,
    map_sub,map_pow,map_add,hX,hC,map_add,map_pow,hX,hC,sub_eq_zero] at hh
  apply frobenius_inj F p
  change ((z+a)^u)^p = (z^u+a)^p
  rw [← pow_mul,plus_prime (p := p) (r := r) (z^u) (by rw [pow_right_comm,hz,one_pow]),
    ← pow_mul,e]
  exact hh

theorem plus_injective [Fact p.Prime] [CharP F p] {m : ℕ}
    (hr : 0 < r) (hs : m ≤ p) (hm : m < (points u p r).card)
    (good : ∀ i < m, Positive F r i u)
    {z : F} (hz : IsPrimitiveRoot z r) :
    Function.Injective (fun s : ↥(range m).powerset => plusValue z s.val) := by
  intro s t eq
  have small (v : ↥(range m).powerset) (i : ℕ) (hi : i ∈ v.val) : i < m :=
    mem_range.mp (mem_powerset.mp v.property hi)
  have deg (v : ↥(range m).powerset) :
      (plusFactors F v.val).natDegree < Fintype.card ↥(points u p r) := by
    rw [Fintype.card_coe]
    apply lt_of_le_of_lt ((plus_degree _).trans (card_le_card (mem_powerset.mp v.property)))
    rwa [card_range]
  let f : ↥(points u p r) → F := fun x => z^x.val
  have hi : Function.Injective f := by
    have lt (x : ↥(points u p r)) : x.val < r := by
      obtain ⟨w,_,he⟩ := mem_image.mp x.property
      rw [← he]
      exact Nat.mod_lt _ hr
    exact fun i j he => Subtype.ext (hz.pow_inj (lt i) (lt j) he)
  have ev (v : ↥(range m).powerset) (w : Grid r) :
      (plusFactors F v.val).eval (z ^ exponent u p w) = plusValue z v.val ^ exponent u p w :=
    plus_eval hz.pow_eq_one fun i h =>
      ((good i (small v i h)).pow _).mul (plus_prime.pow _)
  have ep : plusFactors F s.val = plusFactors F t.val := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi _ (max_lt (deg s) (deg t))
    intro x
    obtain ⟨w,_,he⟩ := mem_image.mp x.property
    have ef : f x = z ^ exponent u p w := (primitive_eq hr hz).mpr
      (by rw [← he]; exact Nat.mod_mod _ _)
    change plusValue z s.val = plusValue z t.val at eq
    rw [ef, ev, ev, eq]
  have lt (v : ↥(range m).powerset) (i : ℕ) (hi : i ∈ v.val) : i < p :=
    (small v i hi).trans_le hs
  apply Subtype.ext
  ext i
  by_cases h : i < p
  · rw [← plus_root (F := F) h (lt s), ← plus_root (F := F) h (lt t), ep]
  · exact iff_of_false (fun hi => h (lt s _ hi)) (fun hi => h (lt t _ hi))

def Checks (n r : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a < n.size*r.sqrt → Plus n r a

theorem conflict [Fact p.Prime] [CharP F p] (hn : 2 ≤ n)
    (e : u*p = n) (hr : 1 < r) (hs : n.size*r.sqrt ≤ p)
    (h : Long n r (n.size^2)) (cop : r.Coprime n) (hc : Checks n r)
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
  have good (a : ℕ) (ha : a < m) : Positive F r a u := by
    by_cases h0 : a = 0
    · intro w _
      simp [h0]
    · exact plus_cofactor e (hc a (by omega) (ha.trans_le (Nat.mul_le_mul_left _ le)))
  have pos : 0 < r := by omega
  have unique := plus_injective pos ((Nat.mul_le_mul_left _ le).trans hs) hm good hz
  obtain ⟨x,y,ne,eq⟩ := collide (u := u) (p := p) kr (Nat.lt_succ_sqrt t)
  have bound (w : Grid (k+1)) :
      (X ^ exponent u p w : Polynomial F).natDegree < Fintype.card ↥(range m).powerset := by
    rw [natDegree_X_pow, Fintype.card_coe, card_powerset, card_range]
    exact balanced_bound hn e hk w
  have ev (v : ↥(range m).powerset) (w : Grid (k+1)) :
      (X ^ exponent u p w : Polynomial F).eval (plusValue z v.val) =
      (plusFactors F v.val).eval (z ^ exponent u p w) := by
    rw [eval_pow, eval_X]
    symm
    apply plus_eval hz.pow_eq_one
    intro a ha
    exact ((good a (mem_range.mp (mem_powerset.mp v.property ha))).pow _).mul (plus_prime.pow _)
  have pol : (X ^ exponent u p x : Polynomial F) = X ^ exponent u p y := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ unique _ (max_lt (bound x) (bound y))
    intro v
    rw [ev v x, ev v y, (primitive_eq pos hz).mpr eq]
  exact (inj _).ne ne (by simpa only [natDegree_X_pow] using congrArg natDegree pol)

theorem sufficient (hn : 2 ≤ n) (np : NotPower n) (hr : 1 < r)
    (big : n.size*r.sqrt ≤ n.minFac) (cop : r.Coprime n) (h : Long n r (n.size^2)) (hc : Checks n r) : n.Prime := by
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
  have hnz : ¬ p ∣ r := (hp.coprime_iff_not_dvd).mp ((cop.symm.coprime_dvd_left hd))
  have : NeZero (r : E) := ⟨fun eq => hnz ((CharP.cast_eq_zero_iff E p r).mp eq)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  exact conflict hn e hr big h cop hc (grid_inj h2 hp hq hu hne) hz

end BitRace.EF.Criterion.Single
