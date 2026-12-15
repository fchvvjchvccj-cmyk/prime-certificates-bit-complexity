import BitRace.EF.Criterion.SingleOrbit

/-! 线性因子可重复。固定总次数 m，允许使用 m+1 个平移量，得到中心二项式个插值值。 -/

namespace BitRace.EF.Criterion.Single

open UniformPair UniformPair.Single Polynomial Finset

variable {F : Type} [Field F] {u p r m k : ℕ}

abbrev Choice (m : ℕ) := Sym (Fin (m+1)) m

theorem card_choice (m : ℕ) : Fintype.card (Choice m) = m.centralBinom := by
  unfold Choice
  rw [Sym.card_sym_eq_choose,Nat.centralBinom_eq_two_mul_choose,Fintype.card_fin,
    show m+1+m-1 = 2*m by omega]

noncomputable def terms (F : Type) [Field F] (s : Choice m) : Multiset F :=
  s.toMultiset.map (fun i => -(i.val : F))

noncomputable def many (F : Type) [Field F] (s : Choice m) : Polynomial F :=
  ((terms F s).map (fun v => X-C v)).prod

theorem low (s : Choice m) : (many F s).natDegree ≤ m := by
  apply (natDegree_multiset_prod_le _).trans
  simp only [Multiset.map_map,Function.comp_def,natDegree_X_sub_C,Multiset.map_const',
    Multiset.sum_replicate,terms,Sym.card_coe,smul_eq_mul,mul_one,le_rfl]

theorem many_inj [Fact p.Prime] [CharP F p] (hp : m < p) :
    Function.Injective (many (m := m) F) := by
  intro s t e
  have he := congrArg roots e
  rw [many,many,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at he
  have i : Function.Injective (fun i : Fin (m+1) => -(i.val : F)) := by
    intro x y h
    exact Fin.ext (CharP.natCast_injOn_Iio F p (by omega : x.val < p) (by omega : y.val < p)
      (neg_inj.mp h))
  exact Sym.ext (Multiset.map_injective i he)

theorem many_eval {z : F} (hz : z^r = 1) (s : Choice m)
    (h : ∀ i, i ≤ m → Positive F r i k) :
    (many F s).eval (z^k) = ((many F s).eval z)^k := by
  simp only [many,terms,eval_multiset_prod,Multiset.map_map,Function.comp_def,eval_sub,
    eval_X,eval_C,sub_neg_eq_add,← Multiset.prod_map_pow]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro i _
  exact (h _ (Nat.le_of_lt_succ i.isLt) _ hz).symm

noncomputable def atRoot (z : F) (s : Choice m) := (many F s).eval z

theorem many_root [Fact p.Prime] [CharP F p] (hr : 0 < r) (hp : m < p)
    (hm : m < (points u p r).card) (good : ∀ i, i ≤ m → Positive F r i u)
    {z : F} (hz : IsPrimitiveRoot z r) : Function.Injective (atRoot (m := m) z) := by
  intro s t e
  let f : ↥(points u p r) → F := fun x => z^x.val
  have hi : Function.Injective f := by
    have lt (x : ↥(points u p r)) : x.val < r := by
      obtain ⟨w,_,he⟩ := mem_image.mp x.property
      rw [← he]
      exact Nat.mod_lt _ hr
    exact fun i j he => Subtype.ext (hz.pow_inj (lt i) (lt j) he)
  have ev (v : Choice m) (w : Grid r) :
      (many F v).eval (z ^ exponent u p w) = atRoot z v ^ exponent u p w :=
    many_eval hz.pow_eq_one v fun i h =>
      ((good i h).pow _).mul (plus_prime.pow _)
  have deg (v : Choice m) : (many F v).natDegree < Fintype.card ↥(points u p r) := by
    rw [Fintype.card_coe]
    exact (low _).trans_lt hm
  apply many_inj (F := F) hp
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi _ (max_lt (deg s) (deg t))
  intro x
  obtain ⟨w,_,he⟩ := mem_image.mp x.property
  have ef : f x = z ^ exponent u p w := (primitive_eq hr hz).mpr
    (by rw [← he]; exact Nat.mod_mod _ _)
  rw [ef,ev s,ev t,e]

end BitRace.EF.Criterion.Single
